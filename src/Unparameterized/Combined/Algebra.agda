module Unparameterized.Combined.Algebra (S : Set) (A : Set₁) where

open import Data.Unit  using (⊤; tt)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (refl)

open import Unparameterized.Core.Free
open import Unparameterized.Core.Lawful
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Effects.Exception

open Functor ⦃...⦄

-- Signature: state + file, both pure functors, no Opr
Sg : Set₁ → Set₁
Sg = StateOp S + FileOpS

R : Set₁
R = Maybe A × S

D : Set₁
D = S → HFile R

αD : StateFileSigD → D
αD (i₁ (get k))    = λ s → k s s
αD (i₁ (put s' k)) = λ _ → k s'
αD (i₂ f)          = λ s → algFile (fmap (λ (k : D) → k s) f)

lawfulSg : Lawful Sg
lawfulSg = lawful+ lawfulState lawfulFile

module G = Gen StateFileSiglawfulSg D αD

Full : Set₁ → Set₁
Full = G.S              -- = Exc J + (StateOp S + FileOpS)

C : Set₁
C = G.C

algD : Full Continuation → C
algD = G.algE

----------------------------------------------------------------------
-- Operation shapes (placeholders in eq7-9 and tensor laws)

oGet : ∀ {K : Set₁} → (S → K) → StateFileSigK
oGet Continuation = i₁ (get c)

oPut : S → ∀ {K : Set₁} → (⊤ → K) → StateFileSigK
oPut s Continuation = i₁ (put s (c tt))

oFopen : String → ∀ {K : Set₁} → (⊤ → K) → StateFileSigK
oFopen p Continuation = i₂ (fopen p (c tt))

oFread : ∀ {K : Set₁} → (String → K) → StateFileSigK
oFread Continuation = i₂ (fread c)

oFwrite : String → ∀ {K : Set₁} → (⊤ → K) → StateFileSigK
oFwrite s Continuation = i₂ (fwrite s (c tt))

oFclose : ∀ {K : Set₁} → (⊤ → K) → StateFileSigK
oFclose Continuation = i₂ (fclose (c tt))

nGet : G.Natural S oGet
nGet f Continuation = refl
nPut : ∀ s → G.Natural ⊤ (oPut s)
nPut s f Continuation = refl
nFopen : ∀ p → G.Natural ⊤ (oFopen p)
nFopen p f Continuation = refl
nFread : G.Natural String oFread
nFread f Continuation = refl
nFwrite : ∀ s → G.Natural ⊤ (oFwrite s)
nFwrite s f Continuation = refl
nFclose : G.Natural ⊤ oFclose
nFclose f Continuation = refl