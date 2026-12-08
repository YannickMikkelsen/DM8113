module Parameterized.Combined.ExcLaws (I : Set) (A : Set₁) where

open import Relation.Binary.PropositionalEquality using (_≡_)


open import Parameterized.Core.IndexedFree
open import Parameterized.Core.Lawful
open import Parameterized.Core.EquationalTheory
open import Parameterized.Effects.Exception
open import Parameterized.Combined.Algebra
open import Parameterized.Effects.State
open import Parameterized.Effects.File

-- open CombinedAlgebra I A

-- module ExcLawsTheory = ExcTheory StateFileSig ⦃ fSg ⦄ lawfulSg FileCarrier αD

----------------------------------------------------------------------
-- Teorien for Exc: lovene fra Gen (de ubetingede)

module ExcTheory {I : Set}
                 (Σ : (I → I → Set₁) → (I → I → Set₁)) ⦃ fΣ : Functor Σ ⦄
                 (L : Lawful Σ)
                 (D : I → Set₁)
                 (αD : ∀ {a j} → Σ (λ i _ → D i) a j → D a) where

  open Gen Σ L D αD

  data ExcAx : ∀ {i j : I} {Γ A : Set₁} → Equation S Γ A i j → Set₁ where
    ax-catch-end    : ∀ {i j}     X   → ExcAx (eq-Catch-End {i} {j} X)
    ax-catch-throw  : ∀ {i k j}   X   → ExcAx (eq-Catch-Throw {i} {k} {j} X)
    ax-end-through  : ∀ {i k j}   X   → ExcAx (eq-End-Through {i} {k} {j} X)
    ax-catch-bind   : ∀ {i k j}   X   → ExcAx (eq-Catch-Bind {i} {k} {j} X)
    ax-bind-end     : ∀ {i k j}   X W → ExcAx (eq-Bind-lovene {i} {k} {j} X W)
    ax-throw-bind   : ∀ {i k j}   X   → ExcAx (eq-Throw-Bind {i} {k} {j} X)
    ax-catch-distr  : ∀ {i k m j} X W → ExcAx (eq-Catch-Distr {i} {k} {m} {j} X W)

  -- algE er en model af Exc-teorien: beviserne er de -ok-lemmaer, vi allerede har
  excModel : Models {Σ = S} ExcAx {C = C} algE
  excModel _ (ax-catch-end X)     = eq-Catch-End-ok X
  excModel _ (ax-catch-throw X)   = eq-Catch-Throw-ok X
  excModel _ (ax-end-through X)   = eq-End-Through-ok X
  excModel _ (ax-catch-bind X)    = eq-Catch-Bind-ok X
  excModel _ (ax-bind-end X W)    = eq-Bind-lovene-ok X W
  excModel _ (ax-throw-bind X)    = eq-Throw-Bind-ok X
  excModel _ (ax-catch-distr X W) = eq-Catch-Distr-ok X W


module InterTheory (I : Set) (A : Set₁) where

  open CombinedAlgebra I A
  open Interactions

  data InterAx : ∀ {i j : I} {Γ R : Set₁} → Equation Full Γ R i j → Set₁ where
    -- get
    ax-catch-get   : ∀ {a : Set} (proj : ProjL I a) i m j X
                    → InterAx (IGet.catch-op proj i m j X)
    ax-throw-get   : ∀ {a : Set} (proj : ProjL I a) i m j X
                    → InterAx (IGet.throw-op proj i m j X)
    ax-end-get     : ∀ {a : Set} (proj : ProjL I a) i m j X W
                    → InterAx (IGet.end-op proj i m j X W)

    -- put
    ax-catch-put    : ∀ {a : Set} (inj : InjL I a I) v i m j X
                    → InterAx (IPut.catch-op inj v i m j X)
    ax-throw-put    : ∀ {a : Set} (inj : InjL I a I) v i m j X
                    → InterAx (IPut.throw-op inj v i m j X)
    ax-end-put      : ∀ {a : Set} (inj : InjL I a I) v i m j X W
                    → InterAx (IPut.end-op inj v i m j X W)

    -- fopen
    ax-catch-fopen  : ∀ getOC i (p : getOC i ≡ Closed) injₒ f m j X
                    → InterAx (IFopen.catch-op getOC i p injₒ f m j X)
    ax-throw-fopen  : ∀ getOC i (p : getOC i ≡ Closed) injₒ f m j X
                    → InterAx (IFopen.throw-op getOC i p injₒ f m j X)
    ax-end-fopen    : ∀ getOC i (p : getOC i ≡ Closed) injₒ f m j X W
                    → InterAx (IFopen.end-op getOC i p injₒ f m j X W)

    -- fread
    ax-catch-fread  : ∀ getOC i (p : getOC i ≡ Open) m j X
                    → InterAx (IFread.catch-op getOC i p m j X)
    ax-throw-fread  : ∀ getOC i (p : getOC i ≡ Open) m j X
                    → InterAx (IFread.throw-op getOC i p m j X)
    ax-end-fread    : ∀ getOC i (p : getOC i ≡ Open) m j X W
                    → InterAx (IFread.end-op getOC i p m j X W)

    -- fwrite
    ax-catch-fwrite : ∀ getOC i (p : getOC i ≡ Open) s m j X
                    → InterAx (IFwrite.catch-op getOC i p s m j X)
    ax-throw-fwrite : ∀ getOC i (p : getOC i ≡ Open) s m j X
                    → InterAx (IFwrite.throw-op getOC i p s m j X)
    ax-end-fwrite   : ∀ getOC i (p : getOC i ≡ Open) s m j X W
                    → InterAx (IFwrite.end-op getOC i p s m j X W)

    -- fclose
    ax-catch-fclose : ∀ getOC i (p : getOC i ≡ Open) injc m j X
                    → InterAx (IFclose.catch-op getOC i p injc m j X)
    ax-throw-fclose : ∀ getOC i (p : getOC i ≡ Open) injc m j X
                    → InterAx (IFclose.throw-op getOC i p injc m j X)
    ax-end-fclose   : ∀ getOC i (p : getOC i ≡ Open) injc m j X W
                    → InterAx (IFclose.end-op getOC i p injc m j X W)

  interModel : Models {Σ = Full} ⦃ fFull ⦄ InterAx {C = Continuation} algD
  interModel _ (ax-catch-get proj i m j X)    = IGet.catch-op-ok proj i m j X
  interModel _ (ax-throw-get proj i m j X)    = IGet.throw-op-ok proj i m j X
  interModel _ (ax-end-get proj i m j X W)    = IGet.end-op-ok proj i m j X W

  interModel _ (ax-catch-put inj v i m j X)    = IPut.catch-op-ok inj v i m j X
  interModel _ (ax-throw-put inj v i m j X)    = IPut.throw-op-ok inj v i m j X
  interModel _ (ax-end-put inj v i m j X W)    = IPut.end-op-ok inj v i m j X W

  interModel _ (ax-catch-fopen getOC i p injₒ f m j X)  = IFopen.catch-op-ok getOC i p injₒ f m j X
  interModel _ (ax-throw-fopen getOC i p injₒ f m j X)  = IFopen.throw-op-ok getOC i p injₒ f m j X
  interModel _ (ax-end-fopen getOC i p injₒ f m j X W)  = IFopen.end-op-ok getOC i p injₒ f m j X W

  interModel _ (ax-catch-fread getOC i p m j X)   = IFread.catch-op-ok getOC i p m j X
  interModel _ (ax-throw-fread getOC i p m j X)   = IFread.throw-op-ok getOC i p m j X
  interModel _ (ax-end-fread getOC i p m j X W)   = IFread.end-op-ok getOC i p m j X W

  interModel _ (ax-catch-fwrite getOC i p s m j X) = IFwrite.catch-op-ok getOC i p s m j X
  interModel _ (ax-throw-fwrite getOC i p s m j X) = IFwrite.throw-op-ok getOC i p s m j X
  interModel _ (ax-end-fwrite getOC i p s m j X W) = IFwrite.end-op-ok getOC i p s m j X W

  interModel _ (ax-catch-fclose getOC i p injc m j X) = IFclose.catch-op-ok getOC i p injc m j X
  interModel _ (ax-throw-fclose getOC i p injc m j X) = IFclose.throw-op-ok getOC i p injc m j X
  interModel _ (ax-end-fclose getOC i p injc m j X W) = IFclose.end-op-ok getOC i p injc m j X W