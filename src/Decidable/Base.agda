open import Agda.Primitive using (Level)
open import Coproduct using (_⨄_; inl; inr)
open import Coproduct.Observational.Equality
open import DependentPair.Base
open import Empty using (Empty; ex-falso)
open import Empty.Negation using (¬_; neg-impl)
open import Empty.Negation.DeMorgan
open import Function using (_∘_; id)
open import Identity using (_≡_; _≢_; inv; tr; refl; ap)
open import Nat.Base
open import Nat.Observational.Equality using (Eq-Nat; equiv-Eq-Nat)
open import Type using (Type; _⊔_; lsuc)
open import Unit using (Unit)
open import Fin.Base using (Fin; Eq-Fin; [_]⟨_⟩)
open import Bool.Base using (Bool; true; false)
open import Int.Base using (Int; RawInt)

import Fin.Observational.Equality as FinObsEq
import Fin.NatModK+1 as FinMod
import Nat.Divides as Divides
import Nat.Dist as Dist
import Nat.Leq as Leq
import Nat.Less as Less
import DependentPair.Identification as PairEq
import Int.Base as Int

module Decidable.Base where

decidable : {l : Level} -> Type l -> Type l
decidable A = A ⨄ (¬ A)

decidable-family : {l1 l2 : Level} {A : Type l1} -> (P : A -> Type l2) -> Type (l1 ⊔ l2)
decidable-family P = ∀ x -> decidable (P x)

has-decidable-eq : Type -> Type
has-decidable-eq A = (x y : A) -> decidable (x ≡ y)

unit : decidable Unit
unit = inl Unit.unit

empty : decidable Empty
empty = inr id

neg : {A : Type} -> decidable A -> decidable (¬ A)
neg (inl a) = inr λ ¬a -> ex-falso (¬a a)
neg (inr ¬a) = inl ¬a

double-neg : {A : Type} -> decidable A -> ¬ ¬ A -> A
double-neg decide-a neg with decide-a 
... | inl a = a
... | inr not-a = ex-falso (neg not-a)

eq-unit : has-decidable-eq Unit
eq-unit Unit.unit Unit.unit = inl refl

{-
  TODO: Define datatypes for Isomorphisms and Embeddings with their respective properties
-}
embed-has-decidable-eq : {A B : Type}
  -> (equiv : A <--> B)
  -> ((b : B) -> (fst equiv (snd equiv b)) ≡ b)
  -> has-decidable-eq A
  -> has-decidable-eq B
embed-has-decidable-eq (from , to) id-comp decide-eq b1 b2 = resolve where 
  simplify : from (to b1) ≡ from (to b2) -> b1 ≡ b2
  simplify rewrite id-comp b1 | id-comp b2 = id

  resolve : decidable (b1 ≡ b2)
  resolve with decide-eq (to b1) (to b2)
  ... | inl a1-eq-a2 = inl (simplify (ap from a1-eq-a2))
  ... | inr a1-neq-a2 = inr λ a1-eq-a2 -> a1-neq-a2 (ap to a1-eq-a2)

{-
  Exercise 8.2

  Note: in the case where we assume that ¬ (decidable A) = ¬ (A ⨄ ¬ A), we prove by contradiction because
  this assumption implies that (¬ A) × (¬ ¬ A) holds
-}
decidable-is-decidable : {A : Type} -> decidable (decidable A) -> decidable A
decidable-is-decidable (inl dec-a) = dec-a
decidable-is-decidable (inr not-dec-a) with de-morgan-or not-dec-a 
... | (not-a , not-not-a) = ex-falso (not-not-a not-a)

coproduct : {A B : Type}
  -> decidable A
  -> decidable B
  -> decidable (A ⨄ B)
coproduct (inl a) _ = inl (inl a)
coproduct (inr _) (inl b) = inl (inr b)
coproduct (inr ¬a) (inr ¬b) = inr λ where
  (inl a) -> ¬a a
  (inr b) -> ¬b b

product : {A B : Type}
  -> decidable A
  -> decidable B
  -> decidable (A × B)
product (inl a) (inl b) = inl (a , b)
product (inl a) (inr ¬b) = inr (¬b ∘ snd)
product (inr ¬a) (inl b) = inr (¬a ∘ fst)
product (inr ¬a) (inr _) = inr (¬a ∘ fst)

function : {A B : Type}
  -> decidable A
  -> decidable B
  -> decidable (A -> B)
function _ (inl b) = inl λ _ -> b
function (inl a) (inr ¬b) = inr λ f -> ¬b (f a)
function (inr ¬a) (inr ¬b) = inl (ex-falso ∘ ¬a)

from-bijection-fwd : {A B : Type}
  -> A <--> B
  -> decidable A
  -> decidable B
from-bijection-fwd (f , _) (inl a) = inl (f a)
from-bijection-fwd (_ , g) (inr ¬a) = inr (¬a ∘ g)

from-bijection-bck : {A B : Type}
  -> A <--> B
  -> decidable B
  -> decidable A
from-bijection-bck (_ , g) (inl b) = inl (g b)
from-bijection-bck (f , _) (inr ¬b) = inr (¬b ∘ f)

from-bijection : {A B : Type}
  -> A <--> B
  -> decidable A <--> decidable B
from-bijection a<->b = from-bijection-fwd a<->b , from-bijection-bck a<->b

to-decidable-pair : {A B : Type}
  -> decidable A
  -> (A -> decidable B)
  -> decidable (A × B)
to-decidable-pair (inl a) f = product (inl a) (f a)
to-decidable-pair (inr notA) f = inr λ { (a , _) -> notA a}

to-decidable-function : {A B : Type}
 -> decidable A
 -> (A -> decidable B)
 -> decidable (A -> B)
to-decidable-function (inl a) f = function (inl a) (f a)
to-decidable-function (inr notA) f = inl (ex-falso ∘ notA)

eq-obs-nat : ∀ m n -> decidable (Eq-Nat m n)
eq-obs-nat zero zero = unit
eq-obs-nat zero (suc n) = empty
eq-obs-nat (suc m) zero = empty
eq-obs-nat (suc m) (suc n) = eq-obs-nat m n

eq-nat : has-decidable-eq Nat
eq-nat m n = from-bijection-bck (equiv-Eq-Nat m n) (eq-obs-nat m n)

less-nat : ∀ m n -> decidable (m < n)
less-nat m n with Less.connected m n 
... | Less.Connected.low lo = inl lo
... | Less.Connected.middle eq = inr (Less.when-equal eq)
... | Less.Connected.high hi = inr (Less.asym hi)

leq-nat : ∀ m n -> decidable (m ≤ n)
leq-nat m n with Less.connected m n 
... | Less.Connected.low lo = inl (Leq.when-less lo)
... | Less.Connected.middle eq = inl (Leq.when-eq eq)
... | Less.Connected.high hi = inr (Less.not-leq-fwd hi)

eq-obs-fin : ∀ {k} -> (x y : Fin k) -> decidable (Eq-Fin x y)
eq-obs-fin Fin.base Fin.base = unit
eq-obs-fin Fin.base (Fin.i _) = empty
eq-obs-fin (Fin.i _) Fin.base = empty
eq-obs-fin (Fin.i x) (Fin.i y) = eq-obs-fin x y

eq-fin : ∀ {k} -> has-decidable-eq (Fin k)
eq-fin x y = from-bijection-bck (FinObsEq.eq-identity x y) (eq-obs-fin x y)

divides-nat : ∀ d x -> decidable (d divides x)
divides-nat zero x = from-bijection-bck (Divides.zero-divides-zero x) (eq-nat x 0)
divides-nat (suc d) x = 
  simplify-dist 
    (from-bijection-fwd (FinMod.effectiveness d x 0) 
    (eq-fin [ x ]⟨ d ⟩ [ 0 ]⟨ d ⟩)) 
  where
    simplify-dist : decidable (suc d divides (dist x 0)) -> decidable (suc d divides x)
    simplify-dist rewrite Dist.right-unit x = id

{-
  Example of function definition by case analysis on a decidable predicate
-}
collatz : Nat -> Nat
collatz n with divides-nat 2 n 
... | inl holds = n /2
... | inr not-holds = 3 * n + 1

all-nat-family-from-leq : {P : Nat -> Type}
  -> decidable (∀ m x -> m ≤ x -> P x)
  -> decidable (∀ x -> P x)
all-nat-family-from-leq {P} = from-bijection-fwd (from , to) where
  from : (∀ m x -> m ≤ x -> P x) -> ∀ x -> P x
  from f x with Leq.exists-leq x
  ... | (m , leq) = f m x leq

  to : (∀ x -> P x) -> ∀ m x -> m ≤ x -> P x
  to f _ x _ = f x

is-lower-bound : (Nat -> Type) -> Nat -> Type
is-lower-bound P n = ∀ x -> P x -> n ≤ x

is-upper-bound : (Nat -> Type) -> Nat -> Type
is-upper-bound P n = ∀ x -> P x -> x ≤ n

{-
  We can also say that n is a lower bound if P(n) holds and, for all elements x < n, P(x) does not hold
-}
is-lower-bound-complement : (Nat -> Type) -> Nat -> Type
is-lower-bound-complement P n = ∀ x -> x < n -> ¬ (P x)

is-upper-bound-complement : (Nat -> Type) -> Nat -> Type
is-upper-bound-complement P n = ∀ x -> n < x -> ¬ (P x)

{-
  Zero is a lower bound for all type families over Nat
-}
zero-is-lower-bound : {P : Nat -> Type} -> is-lower-bound P 0
zero-is-lower-bound _ _ = 0≤n

zero-is-lower-bound-complement : {P : Nat -> Type} -> is-lower-bound-complement P 0
zero-is-lower-bound-complement _ = ex-falso ∘ Less.not-less-than-zero -- nothing is less than 0

lower-bound-from-complement : {P : Nat -> Type}
  -> (n : Nat)
  -> is-lower-bound-complement P n
  -> is-lower-bound P n
lower-bound-from-complement n f x px with Less.connected x n 
... | Less.Connected.low l = ex-falso (f x l px) -- when x < n
... | Less.Connected.middle eq = Leq.when-eq (inv eq) -- when x = n
... | Less.Connected.high h = Leq.when-less h -- when n < x

upper-bound-from-complement : {P : Nat -> Type}
  -> (n : Nat)
  -> is-upper-bound-complement P n
  -> is-upper-bound P n
upper-bound-from-complement n f x px with Less.connected x n 
... | Less.Connected.low l = Leq.when-less l -- when x < n
... | Less.Connected.middle eq = Leq.when-eq eq -- when x = n
... | Less.Connected.high h = ex-falso (f x h px) -- when n < x

upper-bound-to-complement : {P : Nat -> Type}
  -> (n : Nat)
  -> is-upper-bound P n
  -> is-upper-bound-complement P n
upper-bound-to-complement zero f x l px rewrite Leq.when-n≤0 (f x px) = 
  -- contradiction because nothing is less than 0
  Less.not-n<0 l
upper-bound-to-complement (suc n) f (suc x) (s<s l) psx = 
  -- contradiction because applying f to (suc x) yields x ≤ n, but we assumed that n < x
  Less.not-leq-fwd l (Leq.pred (f (suc x) psx))

nat-family-from-leq : {P : Nat -> Type} (m : Nat)
  -> decidable-family P
  -> decidable (∀ x -> m ≤ x -> P x)
  -> decidable (∀ x -> P x)
nat-family-from-leq {P} zero decide-p decide-f = 
  from-bijection-fwd (from , to) decide-f where
    from : (∀ x -> zero ≤ x -> P x) -> ∀ x -> P x
    from f x = f x 0≤n

    to : (∀ x -> P x) -> ∀ x -> zero ≤ x -> P x
    to f x _ = f x

nat-family-from-leq {P} (suc m) decide-p decide-f with decide-p zero 
... | inl p0 = result ih where
  step-down : (∀ x -> m ≤ x -> P (x + 1)) -> ∀ x -> suc m ≤ x -> P x
  step-down f zero _ = p0
  step-down f (suc x) (s≤s l) = f x l

  decide-f' : decidable (∀ x -> suc m ≤ x -> P x) -> decidable (∀ x -> m ≤ x -> P (x + 1))
  decide-f' (inl f) = inl (λ x l -> f (x + 1) (s≤s l))
  decide-f' (inr not-f) = inr (not-f ∘ step-down)

  ih : decidable (∀ x -> P (x + 1))
  ih = nat-family-from-leq m (λ x -> decide-p (x + 1)) (decide-f' decide-f)

  result : decidable (∀ x -> P (x + 1)) -> decidable (∀ x -> P x)
  result (inl f) = inl (λ { zero → p0; (suc x) → f x})
  result (inr not-f) = inr (λ f -> not-f (λ x -> f (x + 1)))

... | inr not-p0 = inr (λ f -> not-p0 (f zero))

function-nat-families : {P Q : Nat -> Type} (m : Nat)
  -> decidable-family P
  -> decidable-family Q
  -> is-upper-bound P m
  -> decidable (∀ x -> P x -> Q x)
function-nat-families {P} {Q} m decide-p decide-q up = 
  nat-family-from-leq (m + 1) decide-p-q (inl f) where
    decide-p-q : ∀ x -> decidable (P x -> Q x)
    decide-p-q x = function (decide-p x) (decide-q x)

    after-m : ∀ x -> (m + 1) ≤ x -> ¬ (P x)
    after-m (suc x) (s≤s l) = upper-bound-to-complement m up (suc x) (Less.from-leq l)

    f : ∀ x -> (m + 1) ≤ x -> P x -> Q x
    f x l = ex-falso ∘ (after-m x l)

nat-decidable-sigma : {P : Nat -> Type} (m : Nat)
  -> decidable-family P
  -> decidable (Σ Nat λ x -> (m ≤ x) × (P x))
  -> decidable (Σ Nat P)
nat-decidable-sigma m dec-P (inl (x , (_ , px))) = inl (x , px)
nat-decidable-sigma zero dec-P (inr f) = inr λ{(x , px) -> f (x , (0≤n , px))}
nat-decidable-sigma {P} (suc m) dec-P (inr f) with dec-P zero 
... | inl p0 = inl (0 , p0)
... | inr not-p0 = result where
  ind-hyp : decidable (Σ Nat λ x -> P (suc x))
  ind-hyp = nat-decidable-sigma m 
    (λ x -> dec-P (suc x))
    (inr λ{(x , (m-leq-x , px)) -> f (suc x , (s≤s m-leq-x , px))})

  not-P-x : ¬ (Σ Nat λ x -> P (suc x)) -> ¬ (Σ Nat P)
  not-P-x f (zero , p0) = not-p0 p0
  not-P-x f (suc x , px) = f (x , px)

  result : decidable (Σ Nat P)
  result with ind-hyp
  ... | inl (x , px) = inl (suc x , px)
  ... | inr f = inr (not-P-x f)

{-
  Exercise 8.10.1

  If we can decide that (Σ Nat λ x -> (m ≤ x) × (P x)), then we can decide that (Σ Nat P)

  Since m is an upper bound, we already know that all x greater than m do not satisfy predicate P. That is:

  ∀ x -> m < x -> ¬ (P x)

  Therefore, we conclude that ¬ (Σ Nat λ x -> (suc m ≤ x) × (P x))
-}
nat-decidable-sigma-bounded : {P : Nat -> Type} (m : Nat)
  -> decidable-family P
  -> is-upper-bound P m
  -> decidable (Σ Nat P)
nat-decidable-sigma-bounded {P} m dec-P upper = nat-decidable-sigma (suc m) dec-P (inr not-P-x) where
  not-P-x : ¬ (Σ Nat λ x -> (suc m ≤ x) × (P x))
  not-P-x (x , (m-leq-x , px)) = upper-bound-to-complement m upper x (Less.from-leq-pred m-leq-x) px

------------------------
-- Boolean Reflection --
------------------------

{-
  A map from a decision (decidable A) to a boolean. Returns true if A holds, false otherwise
-}
to-bool : {A : Type} -> decidable A -> Bool
to-bool (inl _) = true
to-bool (inr _) = false

{-
  A function that receives a decision (decidable A) and the evidence that such decision concludes that `A` holds.
  It returns a value of type A, which we can extract from the decision value because we know that the only possible shape it has is (inl a).
  The value (reflect d), however, does not contain the full information of why A holds. It type-checks because `d` is judgementally equal to an element of the form (inl a),
  but in order to get the full information of why `A` holds, we have to evaluate `d` directly.

  Boolean reflection allows us to offload the evaluation of the decision algorithm to the computer
-}
reflect : {A : Type} -> (d : decidable A) -> to-bool d ≡ true -> A
reflect (inl a) refl = a

-----------
-- Pairs --
-----------

{-
  Exercise 8.6.2
-}
eq-components-to-pair : {A B : Type}
  -> has-decidable-eq A
  -> has-decidable-eq B
  -> has-decidable-eq (A × B)
eq-components-to-pair f g (a1 , b1) (a2 , b2) with (f a1 a2 , g b1 b2) 
-- When a1 ≡ a2 and b1 ≡ b2
... | (inl a1-eq-a2 , inl b1-eq-b2) = inl (PairEq.eq-both-fwd a1-eq-a2 b1-eq-b2)
-- When a1 ≢ a2
... | (inr a1-neq-a2 , _)           = inr (a1-neq-a2 ∘ fst ∘ PairEq.eq-both-bck)
-- When b1 ≢ b2
... | (_ , inr b1-neq-b2)           = inr (b1-neq-b2 ∘ snd ∘ PairEq.eq-both-bck)

eq-pair-to-fst-component : {A B : Type}
  -> has-decidable-eq (A × B)
  -> B -> has-decidable-eq A
eq-pair-to-fst-component f b a1 a2 with f (a1 , b) (a2 , b)
... | inl p1-eq-p2 = inl (fst (PairEq.eq-both-bck p1-eq-p2))
... | inr p1-neq-p2 = inr λ a1-eq-a2 -> p1-neq-p2 (PairEq.eq-both-fwd a1-eq-a2 refl)

eq-pair-to-snd-component : {A B : Type}
  -> has-decidable-eq (A × B)
  -> A -> has-decidable-eq B
eq-pair-to-snd-component f a b1 b2 with f (a , b1) (a , b2)
... | inl p1-eq-p2 = inl (snd (PairEq.eq-both-bck p1-eq-p2))
... | inr p1-neq-p2 = inr λ b1-eq-b2 -> p1-neq-p2 (PairEq.eq-both-fwd refl b1-eq-b2)

eq-pair-from-functions-fwd : {A B : Type}
  -> (B -> has-decidable-eq A)
  -> (A -> has-decidable-eq B)
  -> has-decidable-eq (A × B)
eq-pair-from-functions-fwd f g (a1 , b1) (a2 , b2) = eq-components-to-pair (f b1) (g a1) (a1 , b1) (a2 , b2)

eq-pair-from-functions-bck : {A B : Type}
  -> has-decidable-eq (A × B)
  -> (B -> has-decidable-eq A) × (A -> has-decidable-eq B)
eq-pair-from-functions-bck {A} {B} f = eq-pair-to-fst-component f , eq-pair-to-snd-component f

{-
  Exercise 8.6.1
-}
eq-pair-from-functions : {A B : Type}
  -> ((B -> has-decidable-eq A) × (A -> has-decidable-eq B)) <--> (has-decidable-eq (A × B))
eq-pair-from-functions = (λ{(f , g) -> eq-pair-from-functions-fwd f g}) , eq-pair-from-functions-bck

eq-pair-type-family-fwd : {A : Type} {B : A -> Type}
  -> has-decidable-eq A
  -> (∀ a -> has-decidable-eq (B a))
  -> has-decidable-eq (Σ A B)
eq-pair-type-family-fwd {A} {B} eq-a f (a1 , b1) (a2 , b2) = decide-eq where

  when-eq-a : a1 ≡ a2 -> decidable ((a1 , b1) ≡ (a2 , b2)) 
  when-eq-a a1-eq-a2 with f a2 (tr a1-eq-a2 b1) b2 
  ... | inl b1-eq-b2 = inl (PairEq.eq-both-dep-fwd a1 b1 a2 b2 a1-eq-a2 b1-eq-b2)
  ... | inr b1-neq-b2 = inr λ both-eq -> b1-neq-b2 (PairEq.eq-both-dep-bck-snd a1 b1 a2 b2 a1-eq-a2 both-eq)

  when-neq-a : a1 ≢ a2 -> decidable ((a1 , b1) ≡ (a2 , b2))
  when-neq-a a1-neq-a2 = inr λ both-eq -> a1-neq-a2 (PairEq.eq-both-dep-bck-fst a1 b1 a2 b2 both-eq)

  decide-eq : decidable ((a1 , b1) ≡ (a2 , b2))
  decide-eq with eq-a a1 a2
  ... | inl a1-eq-a2 = when-eq-a a1-eq-a2
  ... | inr a1-neq-a2 = when-neq-a a1-neq-a2

eq-pair-type-family-bck : {A : Type} {B : A -> Type}
  -> has-decidable-eq (Σ A B)
  -> (∀ a -> has-decidable-eq (B a))
eq-pair-type-family-bck f a b1 b2 with f (a , b1) (a , b2) 
... | inl both-eq = inl (PairEq.eq-both-dep-bck-snd a b1 a b2 refl both-eq)
... | inr both-neq = inr λ b1-eq-b2 -> both-neq (PairEq.eq-both-dep-fwd a b1 a b2 refl b1-eq-b2)

{-
  Exercise 8.8.i
-}
eq-pair-type-family : {A : Type} {B : A -> Type}
  -> has-decidable-eq A
  -> (∀ a -> has-decidable-eq (B a)) <--> (has-decidable-eq (Σ A B))
eq-pair-type-family eq-a = eq-pair-type-family-fwd eq-a , eq-pair-type-family-bck

{-
  Exercise 8.8.ii
-}
eq-pair-type-family-section : {A : Type} {B : A -> Type}
  -> (∀ a -> B a)
  -> has-decidable-eq (Σ A B)
  -> has-decidable-eq A
eq-pair-type-family-section f eq-pair a1 a2 with eq-pair (map-section-Σ f a1) (map-section-Σ f a2)
... | inl both-eq = inl (PairEq.map-section-Σ-is-injective f a1 a2 both-eq)
... | inr both-neq = inr (neg-impl both-neq (PairEq.map-section-Σ-same-input f a1 a2))


----------------
-- Coproducts --
----------------

eq-obs-coproduct-fwd : {A B : Type}
  -> has-decidable-eq A
  -> has-decidable-eq B
  -> (x y : A ⨄ B) -> decidable (Eq-Copr x y)
eq-obs-coproduct-fwd f g (inl a1) (inl a2) = f a1 a2
eq-obs-coproduct-fwd f g (inl a1) (inr b2) = empty
eq-obs-coproduct-fwd f g (inr b1) (inl a2) = empty
eq-obs-coproduct-fwd f g (inr b1) (inr b2) = g b1 b2

eq-obs-coproduct-bck-left : {A B : Type}
  -> ((x y : A ⨄ B) -> decidable (Eq-Copr x y))
  -> has-decidable-eq A
eq-obs-coproduct-bck-left f a1 a2 with f (inl a1) (inl a2)
... | inl a1-eq-a2 = inl a1-eq-a2
... | inr a1-neq-a2 = inr a1-neq-a2

eq-obs-coproduct-bck-right : {A B : Type}
  -> ((x y : A ⨄ B) -> decidable (Eq-Copr x y))
  -> has-decidable-eq B
eq-obs-coproduct-bck-right f b1 b2 with f (inr b1) (inr b2)
... | inl b1-eq-b2 = inl b1-eq-b2
... | inr b1-neq-b2 = inr b1-neq-b2

eq-obs-coproduct-bck : {A B : Type}
  -> ((x y : A ⨄ B) -> decidable (Eq-Copr x y))
  -> (has-decidable-eq A) × (has-decidable-eq B)
eq-obs-coproduct-bck f = eq-obs-coproduct-bck-left f , eq-obs-coproduct-bck-right f

eq-obs-coproduct : {A B : Type}
  -> ((has-decidable-eq A) × (has-decidable-eq B)) <--> ((x y : A ⨄ B) -> decidable (Eq-Copr x y))
eq-obs-coproduct = ((λ{(eq-a , eq-b) -> eq-obs-coproduct-fwd eq-a eq-b})) , eq-obs-coproduct-bck

decidable-eq-obs-to-has-decidable-eq-coproduct : {A B : Type}
  -> ((x y : A ⨄ B) -> decidable (Eq-Copr x y))
  -> has-decidable-eq (A ⨄ B)
decidable-eq-obs-to-has-decidable-eq-coproduct f x y = from-bijection-bck equiv-Eq-Copr (f x y)

has-decidable-eq-to-decidable-eq-obs-coproduct : {A B : Type}
  -> has-decidable-eq (A ⨄ B)
  -> ((x y : A ⨄ B) -> decidable (Eq-Copr x y))
has-decidable-eq-to-decidable-eq-obs-coproduct f x y = from-bijection-fwd equiv-Eq-Copr (f x y)

eq-obs-iff-decidable-eq-coproduct : {A B : Type}
  -> ((x y : A ⨄ B) -> decidable (Eq-Copr x y)) <--> (has-decidable-eq (A ⨄ B))
eq-obs-iff-decidable-eq-coproduct = decidable-eq-obs-to-has-decidable-eq-coproduct , has-decidable-eq-to-decidable-eq-obs-coproduct

{-
  Exercise 8.7.b.1
-}
eq-coproduct : {A B : Type}
  -> ((has-decidable-eq A) × (has-decidable-eq B)) <--> (has-decidable-eq (A ⨄ B))
eq-coproduct = Equiv.trans eq-obs-coproduct eq-obs-iff-decidable-eq-coproduct

--------------
-- Integers --
--------------

eq-raw-int : has-decidable-eq RawInt
eq-raw-int = raw-int where   
  zero-and-pos : has-decidable-eq (Unit ⨄ Nat)
  zero-and-pos = fst eq-coproduct (eq-unit , eq-nat)

  raw-int : has-decidable-eq (Nat ⨄ (Unit ⨄ Nat))
  raw-int = fst eq-coproduct (eq-nat , zero-and-pos)

{-
  Exercise 8.7.b.2
-}
eq-int : has-decidable-eq Int
eq-int = embed-has-decidable-eq (swap Int.raw-equiv) Int.from-raw-to-raw eq-raw-int
