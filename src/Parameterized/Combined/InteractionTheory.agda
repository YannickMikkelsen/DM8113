module Parameterized.Combined.InteractionTheory where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Unit using (⊤; tt)
open import Data.String using (String)

open import Parameterized.Core.IndexedFree
open import Parameterized.Core.Lawful
open import Parameterized.Core.EquationalTheory
open import Parameterized.Combined.Algebra
open import Parameterized.Effects.State
open import Parameterized.Effects.File
open import Parameterized.Effects.Exception
open import Parameterized.Combined.ExceptionLaws

module InteractionTheory (I : Set) (A : Set₁) where

  open CombinedAlgebra I A
  open ExcLaws {I = I} StateFileSig ⦃ fSg ⦄ lawfulSg FileCarrier αD  
  module Interactions where


    -- get : fortsættelsen starter i samme tilstand
    module IGet {a : Set} (proj : ProjL I a) (i m j : I) (X : Set) =
      Inter a i i m j
        (λ {K} {j'} c → i₁ (get  proj c))
        (λ f c → refl) X

    -- put : fortsættelsen starter i inj i₀ v
    module IPut {a : Set} (inj : InjL I a I) (v : a) (i m j : I) (X : Set) =
      Inter ⊤ i (inj i v) m j
        (λ {K} {j'} c → i₁ (put  inj v (c tt)))
        (λ f c → refl) X

    -- fopen: kræver getOC i₀ ≡ Closed, fortsættelsen starter i injₒ i₀ SOpen
    module IFopen (getOC : ProjF I) (i : I) (p : getOC i ≡ Closed)
                  (injₒ : InjF I Open I) (f : String) (m j : I) (X : Set) =
      Inter ⊤ i (injₒ i SOpen) m j
        (λ {K} {j'} c → i₂ (fopen getOC p injₒ f (c tt)))
        (λ g c → refl) X

    -- fread: kræver getOC i₀ ≡ Open, fortsættelsen får en String
    module IFread (getOC : ProjF I) (i : I) (p : getOC i ≡ Open) (m j : I) (X : Set) =
      Inter String i i m j
        (λ {K} {j'} c → i₂ (fread getOC p c))
        (λ f c → refl) X

    -- fwrite
    module IFwrite (getOC : ProjF I) (i : I) (p : getOC i ≡ Open) (s : String)
                   (m j : I) (X : Set) =
      Inter ⊤ i i m j
        (λ {K} {j'} c → i₂ (fwrite getOC p s (c tt)))
        (λ f c → refl) X

    -- fclose: fortsættelsen starter i injc i₀ SClosed
    module IFclose (getOC : ProjF I) (i : I) (p : getOC i ≡ Open)
                   (injc : InjF I Closed I) (m j : I) (X : Set) =
      Inter ⊤ i (injc i SClosed) m j
        (λ {K} {j'} c → i₂ (fclose getOC p injc (c tt)))
        (λ f c → refl) X
  
  open Interactions

  data InterAx : ∀ {i j : I} {Γ R : Set₁} → Equation Full Γ R i j → Set₁ where
    -- get
    ax-catch-get    : ∀ {a : Set} (proj : ProjL I a) i m j X
                    → InterAx (IGet.catch-op proj i m j X)
    ax-throw-get    : ∀ {a : Set} (proj : ProjL I a) i m j X
                    → InterAx (IGet.throw-op proj i m j X)
    ax-end-get      : ∀ {a : Set} (proj : ProjL I a) i m j X W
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
  interModel _ (ax-catch-get proj i m j X)           = IGet.catch-op-ok proj i m j X
  interModel _ (ax-throw-get proj i m j X)           = IGet.throw-op-ok proj i m j X
  interModel _ (ax-end-get proj i m j X W)           = IGet.end-op-ok proj i m j X W

  interModel _ (ax-catch-put inj v i m j X)          = IPut.catch-op-ok inj v i m j X
  interModel _ (ax-throw-put inj v i m j X)          = IPut.throw-op-ok inj v i m j X
  interModel _ (ax-end-put inj v i m j X W)          = IPut.end-op-ok inj v i m j X W

  interModel _ (ax-catch-fopen getOC i p injₒ f m j X)   = IFopen.catch-op-ok getOC i p injₒ f m j X
  interModel _ (ax-throw-fopen getOC i p injₒ f m j X)   = IFopen.throw-op-ok getOC i p injₒ f m j X
  interModel _ (ax-end-fopen getOC i p injₒ f m j X W)   = IFopen.end-op-ok getOC i p injₒ f m j X W

  interModel _ (ax-catch-fread getOC i p m j X)      = IFread.catch-op-ok getOC i p m j X
  interModel _ (ax-throw-fread getOC i p m j X)      = IFread.throw-op-ok getOC i p m j X
  interModel _ (ax-end-fread getOC i p m j X W)      = IFread.end-op-ok getOC i p m j X W

  interModel _ (ax-catch-fwrite getOC i p s m j X)   = IFwrite.catch-op-ok getOC i p s m j X
  interModel _ (ax-throw-fwrite getOC i p s m j X)   = IFwrite.throw-op-ok getOC i p s m j X
  interModel _ (ax-end-fwrite getOC i p s m j X W)   = IFwrite.end-op-ok getOC i p s m j X W

  interModel _ (ax-catch-fclose getOC i p injc m j X)  = IFclose.catch-op-ok getOC i p injc m j X
  interModel _ (ax-throw-fclose getOC i p injc m j X)  = IFclose.throw-op-ok getOC i p injc m j X
  interModel _ (ax-end-fclose getOC i p injc m j X W)  = IFclose.end-op-ok getOC i p injc m j X W