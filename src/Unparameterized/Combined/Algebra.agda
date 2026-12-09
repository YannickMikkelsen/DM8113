module Unparameterized.Combined.Algebra (S : Set) (A : Set₁) where

open import Data.Unit    using (⊤; tt)
open import Data.Maybe   using (Maybe)
open import Data.Product using (_×_)
open import Data.String  using (String)
open import Relation.Binary.PropositionalEquality using (refl; _≡_)

open import Unparameterized.Core.Free
open import Unparameterized.Core.Lawful
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Effects.Exception

open Functor ⦃...⦄

-- Signatur for state og fil (begge rene funktorer)
StateFileSig : Set₁ → Set₁
StateFileSig = StateOp S + FileOpS

ResultState : Set₁
ResultState = Maybe A × S

FileCarrier : Set₁
FileCarrier = S → HFile ResultState

αD : StateFileSig FileCarrier → FileCarrier
αD (i₁ (get k))    = λ s → k s s
αD (i₁ (put s' k)) = λ _ → k s'
αD (i₂ f)          = λ s → algFile (fmap (λ (fn : FileCarrier) → fn s) f)

lawfulSg : Lawful StateFileSig
lawfulSg = lawful+ lawfulState lawfulFile

module G = Gen StateFileSig lawfulSg FileCarrier αD

Full : Set₁ → Set₁
Full = G.ExcSig

Continuation : Set₁
Continuation = G.C

algD : Full Continuation → Continuation
algD = G.algE

----------------------------------------------------------------------
-- Hjælpeoperationer og naturalitet til ligninger og tensor-love

oGet : ∀ {K : Set₁} → (S → K) → StateFileSig K
oGet k = i₁ (get k)

oPut : S → ∀ {K : Set₁} → (⊤ → K) → StateFileSig K
oPut s k = i₁ (put s (k tt))

oFopen : String → ∀ {K : Set₁} → (⊤ → K) → StateFileSig K
oFopen path k = i₂ (fopen path (k tt))

oFread : ∀ {K : Set₁} → (String → K) → StateFileSig K
oFread k = i₂ (fread k)

oFwrite : String → ∀ {K : Set₁} → (⊤ → K) → StateFileSig K
oFwrite content k = i₂ (fwrite content (k tt))

oFclose : ∀ {K : Set₁} → (⊤ → K) → StateFileSig K
oFclose k = i₂ (fclose (k tt))

nGet : Natural StateFileSig S oGet
nGet fn k = refl

nPut : ∀ s → Natural StateFileSig ⊤ (oPut s)
nPut s fn k = refl

nFopen : ∀ path → Natural StateFileSig ⊤ (oFopen path)
nFopen path fn k = refl

nFread : Natural StateFileSig String oFread
nFread fn k = refl

nFwrite : ∀ content → Natural StateFileSig ⊤ (oFwrite content)
nFwrite content fn k = refl

nFclose : Natural StateFileSig ⊤ oFclose
nFclose fn k = refl