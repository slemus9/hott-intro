open import Nat.Base
open import Decidable.Base
open import Type
open import Identity.Base
open import Function.Base
open import Empty.Base
open import Empty.Negation
open import DependentPair
open import Coproduct

import Nat.Add as Add
import Nat.Less as Less
import Nat.Leq as Leq

{-
  The Well Ordering Principle of Natural Numbers states that any non-empty subset of the Natural Numbers has a least element.
  To formulate this principle we use type families over `Nat` instead of subsets, and we try o find the minimal element m such that P(m) holds.
  Since we need to know whether P holds or not for a given number, we need P to be a decidable family.

  To find this minimal element, we require evidence that there exists an element such that P holds (meaning that the subset is not empty), 
  and we need to return the first element m such that P(m) holds. Hence, we need to define a function with the following type:

  Σ Nat P -> Σ Nat (λ m -> P m × ∀ x -> P x -> n ≤ x)
-}
module Nat.WellOrdering (P : Nat -> Type) (decide : decidable-family P) where

  {-
    Helpers to manipulate the invariant conditions of functions traversing a range of numbers
  -}
  private
    step-predicate-addition : ∀ x n
      -> P (suc (x + n))
      -> P (suc x + n)
    step-predicate-addition x n = 
      tr {Nat} {P} {suc (x + n)} {suc x + n} (inv $ Add.left-suc x n)

    step-lower-bound-complement : ∀ x
      -> ¬ (P x)
      -> is-lower-bound-complement P x
      -> is-lower-bound-complement P (suc x)
    step-lower-bound-complement x not-px f y l with Less.less-suc-to-leq l
    ... | inl l = f y l -- when y < x
    ... | inr eq = tr (inv eq) not-px -- when y = x

    step-upper-bound-complement : ∀ m
      -> ¬ (P (suc m))
      -> is-upper-bound-complement P (suc m)
      -> is-upper-bound-complement P m
    step-upper-bound-complement m not-p-suc-m upper x m-less-x with Leq.to-less-or-equal (Less.to-leq m-less-x)
    -- when suc m = x
    ... | inl suc-m-eq-x = tr {Nat} {λ n -> ¬ (P n)} {suc m} {x} suc-m-eq-x not-p-suc-m
    -- when suc m < x
    ... | inr suc-m-less-x = upper x suc-m-less-x

  {-
    It finds the minimum element m in the range [x, x+n] such that P(m) holds. 
    
    To better understand this function, we can start by defining a simpler version, just like we would do in
    any ordinary programming language without dependent types:

    find-minimum : Nat -> Nat -> (Nat -> Bool) -> Nat
    find-minimum x zero p    = x
    find-minimum x (suc n) p = if p x then x else find-minimum (suc x) n p

    As you can see, we are iterating from x to x + n, and we are checking whether p(x) holds on each iteration. 
    We return the first x number such that p(x) returns true (or x + n if we couldn't find any)

    Now, in order to prove that this function in fact finds the minimal number, we refine the types to express some 
    invariants. Namely:

    - P (x + n)
    - ∀ y -> y < x -> ¬ (P y)

    The first invariant is necessary because we need an upper bound such that P holds (because we require the subset to be non-empty).
    Since the recursion stops at x + n, we require evidence that P holds for this last number

    The second invariant helps us track the fact that, when transitioning to the next recursive call from x to suc(x), all elements y that are less
    than x do not fulfill the predicate P(y). This way, when reaching the base case n = 0, we have proof that that we couldn't find the minimal element
    in all the previous recursive calls
  -}
  find-minimum-from : ∀ x n
    -> P (x + n)
    -> is-lower-bound-complement P x
    -> Σ Nat (λ m -> P m × is-lower-bound-complement P m)
  find-minimum-from x zero p f = x , (p , f)
  find-minimum-from x (suc n) p f with decide x
  ... | inl px = x , (px , f) -- P x
  ... | inr not-px = find-minimum-from (suc x) n (step-predicate-addition x n p) (step-lower-bound-complement x not-px f) -- ¬ (P x)

  {-
    Finds the minimum element starting from 0
  -}
  find-minimum : Σ Nat P -> Σ Nat (λ m -> P m × is-lower-bound-complement P m)
  find-minimum (n , p) = 
    find-minimum-from 
      zero 
      n 
      (tr {Nat} {P} {n} {0 + n} (inv $ Add.left-unit n) p)
      zero-is-lower-bound-complement

  well-ordering : Σ Nat P -> Σ Nat (λ m -> P m × is-lower-bound P m)
  well-ordering n with find-minimum n 
  ... | (m , (p , f)) = m , (p , lower-bound-from-complement m f)


  {-
    Given an upper-bound m and any element x such that P(x) holds, we try to find the lowest upper-bound.
    The lowest upper-bound is necessarily an element n such that P(n) holds and is also an upper-bound.
    These two conditions make sure that n is standing at the edge; that is, all x such that P(x) must lie 
    before n (x ≤ n), and all y such that n < y do not satisfy the P (¬P(y)).

    To find such element, we just need to look into the range [x..m]. We start at m, and decrease it one by one until
    P(m) is true or we reach x (in which case x is the lowest upper-bound)
  -}
  find-lowest-upper-bound-complement : ∀ m x
    -> is-upper-bound-complement P m
    -> x ≤ m
    -> P x
    -> Σ Nat (λ n -> P n × is-upper-bound-complement P n)
  find-lowest-upper-bound-complement zero x upper 0≤n px = 0 , (px , upper)
  find-lowest-upper-bound-complement (suc m) x upper x-less-suc-m px with decide (suc m)
  -- when P (suc m): we find that (suc m) is the lowest upper-bound
  ... | inl p-suc-m = suc m , (p-suc-m , upper)
  -- when ¬ (P (suc m))
  ... | inr not-p-suc-m with Leq.when-m≤sn x-less-suc-m
  -- when ¬ (P (suc m)) and x = suc m: we arrive at a contradiction, because both ¬ (P (suc m)) and P (suc m) hold
  ... | inl x-eq-suc-m = ex-falso (not-p-suc-m (tr {Nat} {P} {x} {suc m} x-eq-suc-m px))
  -- when ¬ (P (suc m)) and x ≤ m: we haven't found the lowest upper-bound yet, we keep looking downwards
  ... | inr x-leq-m = find-lowest-upper-bound-complement m x
        (step-upper-bound-complement m not-p-suc-m upper) 
        x-leq-m
        px

  {-
    Exercise 8.10.b

    see: find-lowest-upper-bound-complement
  -}
  find-lowest-upper-bound : ∀ m
    -> is-upper-bound P m
    -> Σ Nat P
    -> Σ Nat (λ n -> P n × is-upper-bound P n)
  find-lowest-upper-bound m upper (x , px) with find-lowest-upper-bound-complement m x 
    (upper-bound-to-complement m upper) 
    (upper x px) 
    px
  ... | (n , (pn , upper-compl)) = (n , (pn , upper-bound-from-complement n upper-compl))
