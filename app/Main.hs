{-# LANGUAGE TupleSections #-}
{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE LambdaCase #-}

module Main where

import qualified Data.ByteString.Char8 as BS
import Data.Maybe (fromJust, isNothing, fromMaybe)
import Control.Monad ( replicateM_, unless, forM, forM_, when, replicateM, filterM )
import Data.List (group, sort, minimumBy, elemIndex, sortBy, findIndices, maximumBy, findIndex, foldl', scanl', elemIndices, find, groupBy, isPrefixOf, tails, transpose, zip5)
import qualified Data.Vector.Mutable as MV
import qualified Data.Vector.Unboxed.Mutable as MUV
import qualified Data.Vector as V
import qualified Data.Vector.Unboxed as UV
import qualified Data.Sequence as Seq
import Data.Sequence (Seq((:<|), (:|>)), (|>), (><))
import Control.Monad.ST (runST, ST, RealWorld)
import Data.STRef ( modifySTRef, newSTRef, readSTRef, writeSTRef, STRef )
import Text.Printf (printf)
import Data.Ord (comparing, Down (Down), compare)
import qualified Data.IntMap.Strict as IM
import qualified Data.HashMap.Strict as HM
import qualified Data.HashSet as HS
import qualified Data.Map as M
-- import qualified Data.Heap as H
import Data.Char (digitToInt, intToDigit, ord)
import Data.Bits (xor, (.&.), (.|.), shiftL, shiftR)
import qualified Data.Set as S
import qualified Data.IntSet as IS
import Debug.Trace (trace, traceShow, traceM, traceShowM)

type Pair = (Int, Int)
type Triple = (Int, Int, Int)
type PPair = (Pair, Pair)
type Binary = [Bool]
type CGrid = V.Vector Char
type Vint = V.Vector Int

readInt :: BS.ByteString -> Int
readInt = fst . fromJust . BS.readInt

readInteger :: BS.ByteString -> Integer
readInteger = fst . fromJust . BS.readInteger

chunk :: Int -> [a] -> [[a]]
chunk _ [] = []
chunk n xs = take n xs : chunk n (drop n xs)

b2s :: Bool -> String
b2s True = "Yes"
b2s False = "No"

-- [a,b)
binSearch :: UV.Unbox a => UV.Vector a -> (a -> Int) -> Int -> Pair
binSearch v p k
    | UV.null v = (0,0)
    | p (UV.head v) > k = (0,0)
    | p (UV.last v) < k = (n,n)
    | otherwise = (lower 0 n, upper 0 n)
    where
        n = UV.length v

        lower l r
            | l == r = l
            | p (v UV.! mid) < k = lower (mid+1) r
            | otherwise = lower l mid
            where
                mid = div (l+r) 2

        upper l r
            | l == r = l
            | p (v UV.! mid) > k = upper l mid
            | otherwise = upper (mid+1) r
            where
                mid = div (l+r) 2

binSearchRange :: Ord b => V.Vector a -> (a -> b) -> Pair -> b -> Pair
binSearchRange v p (initL, initR) k = (lower initL initR, upper initL initR)
    where
        lower l r
            | l == r = l
            | p (v V.! mid) < k = lower (mid+1) r
            | otherwise = lower l mid
            where
                mid = div (l+r) 2

        upper l r
            | l == r = l
            | p (v V.! mid) > k = upper l mid
            | otherwise = upper (mid+1) r
            where
                mid = div (l+r) 2

-- Deque
data Deque s a = Deque {
    front :: STRef s Int,
    back :: STRef s Int,
    size :: Int,
    vec :: MUV.MVector s a
}

newDeque :: UV.Unbox a => Int -> ST s (Deque s a)
newDeque n = do
    f <- newSTRef 0
    b <- newSTRef 0
    v <- MUV.new n
    return $ Deque { front = f, back = b, size = n, vec = v }

-- last insert
enQue :: UV.Unbox a => a -> Deque s a -> ST s ()
enQue x Deque {..} = do
    b <- readSTRef back
    MUV.write vec (b `mod` size) x
    writeSTRef back (b + 1)

-- first insert
enQueFront :: UV.Unbox a => a -> Deque s a -> ST s ()
enQueFront x Deque {..} = do
    f <- readSTRef front
    MUV.write vec ((f - 1) `mod` size) x
    writeSTRef front (f - 1)

push :: UV.Unbox a => a -> Deque s a -> ST s ()
push = enQue

-- first out
deQue :: UV.Unbox a => Deque s a -> ST s a
deQue Deque {..} = do
    f <- readSTRef front
    x <- MUV.read vec (f `mod` size)
    writeSTRef front (f + 1)
    return x

deQue_ :: UV.Unbox a => Deque s a -> ST s ()
deQue_ Deque {..} = do
    f <- readSTRef front
    writeSTRef front (f + 1)

-- last out
pop :: UV.Unbox a => Deque s a -> ST s a
pop Deque {..} = do
    b <- readSTRef back
    x <- MUV.read vec ((b - 1) `mod` size)
    writeSTRef back (b - 1)
    return x

pop_ :: UV.Unbox a => Deque s a -> ST s ()
pop_ Deque {..} = do
    b <- readSTRef back
    writeSTRef back (b - 1)

emptyDeque :: Deque s a -> ST s Bool
emptyDeque Deque {..} = do
    f <- readSTRef front
    b <- readSTRef back
    return (f == b)

clearDeque :: Deque s a -> ST s ()
clearDeque Deque {..} = do
    writeSTRef front 0
    writeSTRef back 0

copyDeque :: UV.Unbox a => Deque s a -> ST s (UV.Vector a)
copyDeque Deque {..} = do
    f <- readSTRef front
    b <- readSTRef back
    let len = b - f
    v <- MUV.new len
    forM_ [0 .. len-1] $ \i -> do
        x <- MUV.read vec ((f + i) `mod` size)
        MUV.write v i x
    UV.freeze v

lengthDeque :: UV.Unbox a => Deque s a -> ST s Int
lengthDeque Deque {..} = do
    f <- readSTRef front
    b <- readSTRef back
    return (b - f)

--Heap
data Heap s a = Heap {
    heapSeg :: SegTree s (Int, a),
    heapBack :: STRef s Int,
    heapSize :: Int
}

newHeap :: (UV.Unbox a, Eq a) => Int -> (a -> a -> a) -> a -> ST s (Heap s a)
newHeap size op e = do
    let op' (i,x) (j,y) = let sel = op x y in if sel == x then (i,x) else (j,y)
    seg <- newSegTree op' (-1, e) (replicate size (-1, e))
    back <- newSTRef 0
    return $ Heap { heapSeg = seg, heapBack = back, heapSize = size }

enHeap :: (UV.Unbox a, Eq a) => a -> Heap s a -> ST s ()
enHeap x Heap {..} = do
    back <- readSTRef heapBack
    updateSegTree heapSeg back (back, x)
    writeSTRef heapBack (back + 1)

deHeap :: (UV.Unbox a, Eq a) => Heap s a -> ST s a
deHeap Heap {..} = do
    (i, res) <- querySegTree heapSeg (0,heapSize)
    updateSegTree heapSeg i (segId heapSeg)
    return res

clearHeap :: (UV.Unbox a, Eq a) => Heap s a -> ST s ()
clearHeap heap@Heap {..} = do
    let clearHeap' = emptyHeap heap >>= \b -> unless b $ do
            _ <- deHeap heap
            clearHeap'

    clearHeap'
    writeSTRef heapBack 0

emptyHeap :: (UV.Unbox a, Eq a) => Heap s a -> ST s Bool
emptyHeap Heap {..} = do
    (i, _) <- querySegTree heapSeg (0,heapSize)
    return (i == -1)

--Segmented Tree
data SegTree s a = SegTree {
    segSize :: Int,
    segTree :: MUV.MVector s a,
    segOp :: a -> a -> a,
    segId :: a
}

newSegTree :: UV.Unbox a => (a -> a -> a) -> a -> [a] -> ST s (SegTree s a)
newSegTree op e xs = do
    let n = length xs
        size = 2 ^ (ceiling (logBase 2 (fromIntegral n)) :: Int)

    tree <- MUV.replicate (2 * size) e

    forM_ (zip [0 .. ] xs) $ \(i,x) -> MUV.write tree (size + i) x

    forM_ [size-1, size-2 .. 1] $ \i -> do
        l <- MUV.read tree (2*i)
        r <- MUV.read tree (2*i + 1)
        MUV.write tree i (op l r)

    return $ SegTree { segSize = size, segTree = tree, segOp = op, segId = e }

updateSegTree :: UV.Unbox a => SegTree s a -> Int -> a -> ST s ()
updateSegTree seg i x = do
    let tree = segTree seg
        size = segSize seg
        op = segOp seg

        go k
            | k == 1 = pure ()
            | otherwise = do
                let p = div k 2
                
                l <- MUV.read tree (2*p)
                r <- MUV.read tree (2*p+1)

                MUV.write tree p (op l r)

                go p

    let k = size + i

    MUV.write tree k x
    go k

modifySegTree :: UV.Unbox a => SegTree s a -> (a -> a) -> Int -> ST s ()
modifySegTree seg f i = do
    let k = segSize seg + i

    x <- MUV.read (segTree seg) k
    updateSegTree seg i (f x)

-- getLine query [ql, qr)
querySegTree :: UV.Unbox a => SegTree s a -> Pair -> ST s a
querySegTree seg (ql, qr) = go 1 0 size
    where
        size = segSize seg
        tree = segTree seg
        op = segOp seg
        e = segId seg

        go node l r
            | qr <= l || r <= ql = pure e
            | ql <= l && r <= qr = MUV.read tree node
            |otherwise = do
                let m = div (l+r) 2

                x <- go (node * 2) l m
                y <- go (node * 2 + 1) m r

                pure $ op x y

-- CSR Graph
data Graph a = Graph {
    adj :: UV.Vector a,
    offset :: UV.Vector Int
}

newGraph :: UV.Unbox a => V.Vector [a] -> Graph a
newGraph g = Graph {..}
    where
        adj = UV.fromList $ concat $ V.toList g
        offset = UV.fromList $ scanl' (+) 0 $ map length $ V.toList g

neighbors :: UV.Unbox a => Graph a -> Int -> UV.Vector a
neighbors Graph {..} v = UV.slice l (r - l) adj
    where
        l = offset UV.! v
        r = offset UV.! (v + 1)

-- mutable CSR
data CSR s a = CSR {
    csrAdj :: MUV.MVector s a,
    csrOffset :: UV.Vector Int
}

replicateCSR :: UV.Unbox a => UV.Vector Int -> ST s (CSR s a)
replicateCSR ls = do
    let offs = UV.scanl (+) 0 ls
    -- adj <- MUV.replicate (UV.last offs) e
    adj <- MUV.new (UV.last offs)
    pure $ CSR {csrAdj = adj, csrOffset = offs}

readCSR :: UV.Unbox a => CSR s a -> Int -> Int -> ST s a
readCSR CSR {.. } i j = MUV.read csrAdj (csrOffset UV.! i + j)

readCSRRow :: UV.Unbox a => CSR s a -> Int -> ST s (UV.Vector a)
readCSRRow CSR {.. } i = do
    let l = csrOffset UV.! i
        r = csrOffset UV.! (i + 1)
    UV.freeze $ MUV.slice l (r - l) csrAdj

writeCSR :: UV.Unbox a => CSR s a -> Int -> Int -> a -> ST s ()
writeCSR CSR {.. } i j = MUV.write csrAdj (csrOffset UV.! i + j)

writeCSRRow :: UV.Unbox a => CSR s a -> Int -> UV.Vector a -> ST s ()
writeCSRRow CSR {.. } i vec = do
    let l = csrOffset UV.! i
        r = csrOffset UV.! (i + 1)
    forM_ [0 .. r - l - 1] $ \j -> MUV.write csrAdj (l + j) (vec UV.! j)

modifyCSR :: UV.Unbox a => CSR s a -> (a -> a) -> Int -> Int -> ST s ()
modifyCSR csr f i j = do
    x <- readCSR csr i j
    writeCSR csr i j (f x)

modifyCSRRow :: UV.Unbox a => CSR s a -> (a -> a) -> Int -> ST s ()
modifyCSRRow csr f i = do
    vec <- readCSRRow csr i
    writeCSRRow csr i (UV.map f vec)

vector2CSR :: UV.Unbox a => V.Vector [a] -> ST s (CSR s a)
vector2CSR vec = do
    let ls = V.map length vec
    csr@CSR {.. } <- replicateCSR (UV.fromList $ V.toList ls)
    forM_ (zip [0 .. ] (concat $ V.toList vec)) $ uncurry (MUV.write csrAdj)
    pure csr


(.:) :: (c -> d) -> (a -> b -> c) -> a -> b -> d
(.:) f g x y = f $ g x y

(|>>) :: a -> (a -> b) -> b
x |>> f = f x

prefixIndices :: String -> String -> [Int]
prefixIndices s t = findIndices (isPrefixOf t) (tails s)

prime :: Int -> UV.Vector Int
prime n = runST $ do
    muv <- MUV.replicate (n+1) True :: ST s (MUV.MVector s Bool)
    MUV.write muv 0 False
    MUV.write muv 1 False

    let g i
            | i > n = pure ()
            | otherwise = do
                b <- MUV.read muv i
                when b $ do
                    forM_ [2 .. div n i] $ \j -> do
                        MUV.write muv (i*j) False

                g (i+1)

    g 2
    UV.findIndices id <$> UV.freeze muv

vid :: Int -> Int -> Int
vid a b = div a b + if mod a b == 0 then 0 else 1

-- This is a template I use for AtCoder contests. The source code is available at https://github.com/pinattutaro/atcoder. -------------------------------------------------------------------------------------------------------------------

main :: IO()
main = putStrLn "hello haskell world!!"