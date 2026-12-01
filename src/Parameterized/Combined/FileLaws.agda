module Parameterized.Combined.FileLaws (I : Set) (A : Set₁) where

open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import Parameterized.Core.IndexedFree
open import Parameterized.Effects.File
open import Parameterized.Effects.Exception
open import Parameterized.Core.EquationalTheory
open import Parameterized.Combined.Algebra

open CombinedAlgebra I A

module FileLaws where

  data FileVars : Set₁ where
    unitFileVal : FileVars
    readVal : String → FileVars
    readPairVal : String → String → FileVars

  eqOpenClose : (i : I) (getOCₒ getOC꜀ : ProjF I)
                (pₒ : getOCₒ i ≡ Closed) (injₒ : InjF I Open I)
                (p꜀ : getOC꜀ (injₒ i SOpen) ≡ Open) (inj꜀ : InjF I Closed I)
                (f : String)
              → inj꜀ (injₒ i SOpen) SClosed ≡ i
              → Equation Full ⊤₁ FileVars i (inj꜀ (injₒ i SOpen) SClosed)
  eqOpenClose i getOCₒ getOC꜀ pₒ injₒ p꜀ inj꜀ f coh =
      (λ _ → op (i₂ (i₂ (fopen getOCₒ pₒ injₒ f
               (op (i₂ (i₂ (fclose getOC꜀ p꜀ inj꜀ (pure unitFileVal)))))))))
    ≐ (λ _ → subst (Free Full FileVars i) (sym coh) (pure unitFileVal))

  eqWriteWrite : (i : I) (getOC : ProjF I) (p : getOC i ≡ Open) (s₁ s₂ : String)
               → Equation Full ⊤₁ FileVars i i
  eqWriteWrite i getOC p s₁ s₂ =
      (λ _ → op (i₂ (i₂ (fwrite getOC p s₁
               (op (i₂ (i₂ (fwrite getOC p s₂ (pure unitFileVal)))))))))
    ≐ (λ _ → op (i₂ (i₂ (fwrite getOC p s₂ (pure unitFileVal)))))

  eqWriteRead : (i : I) (getOC : ProjF I) (p : getOC i ≡ Open) (s : String)
              → Equation Full ⊤₁ FileVars i i
  eqWriteRead i getOC p s =
      (λ _ → op (i₂ (i₂ (fwrite getOC p s
               (op (i₂ (i₂ (fread getOC p (λ r → pure (readVal r))))))))))
    ≐ (λ _ → op (i₂ (i₂ (fwrite getOC p s (pure (readVal s))))))

  eqReadDiscard : (i : I) (getOC : ProjF I) (p : getOC i ≡ Open)
                → Equation Full ⊤₁ FileVars i i
  eqReadDiscard i getOC p =
      (λ _ → op (i₂ (i₂ (fread getOC p (λ _ → pure unitFileVal)))))
    ≐ (λ _ → pure unitFileVal)

  eqReadWrite : (i : I) (getOC : ProjF I) (p : getOC i ≡ Open)
              → Equation Full ⊤₁ FileVars i i
  eqReadWrite i getOC p =
      (λ _ → op (i₂ (i₂ (fread getOC p (λ s →
               op (i₂ (i₂ (fwrite getOC p s (pure unitFileVal)))))))))
    ≐ (λ _ → pure unitFileVal)

  eqReadRead : (i : I) (getOC : ProjF I) (p : getOC i ≡ Open)
             → Equation Full ⊤₁ FileVars i i
  eqReadRead i getOC p =
      (λ _ → op (i₂ (i₂ (fread getOC p (λ s →
               op (i₂ (i₂ (fread getOC p (λ s' → pure (readPairVal s s'))))))))))
    ≐ (λ _ → op (i₂ (i₂ (fread getOC p (λ s → pure (readPairVal s s))))))

  eqOpenClose-ok : ∀ i getOCₒ getOC꜀ pₒ injₒ p꜀ inj꜀ f
    → (coh : inj꜀ (injₒ i SOpen) SClosed ≡ i)
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD
               (eqOpenClose i getOCₒ getOC꜀ pₒ injₒ p꜀ inj꜀ f coh)
  eqOpenClose-ok i getOCₒ getOC꜀ pₒ injₒ p꜀ inj꜀ f coh gen _
    with inj꜀ (injₒ i SOpen) SClosed | coh
  ... | .i | refl = refl

  eqWriteWrite-ok : ∀ i getOC p s₁ s₂
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqWriteWrite i getOC p s₁ s₂)
  eqWriteWrite-ok i getOC p s₁ s₂ gen _ = refl

  eqWriteRead-ok : ∀ i getOC p s
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqWriteRead i getOC p s)
  eqWriteRead-ok i getOC p s gen _ = refl

  eqReadDiscard-ok : ∀ i getOC p
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqReadDiscard i getOC p)
  eqReadDiscard-ok i getOC p gen _ = refl

  eqReadWrite-ok : ∀ i getOC p
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqReadWrite i getOC p)
  eqReadWrite-ok i getOC p gen _ = refl

  eqReadRead-ok : ∀ i getOC p
    → respects {Σ = Full} {C = Continuation} ⦃ fFull ⦄ algD (eqReadRead i getOC p)
  eqReadRead-ok i getOC p gen _ = refl

data FileAx : ∀ {i j : I} {Γ Q : Set₁} → Equation Full Γ Q i j → Set₁ where
  ax-open-close   : ∀ (i : I) (getOCₒ getOC꜀ : ProjF I)
                      (pₒ : getOCₒ i ≡ Closed) (injₒ : InjF I Open I)
                      (p꜀ : getOC꜀ (injₒ i SOpen) ≡ Open) (inj꜀ : InjF I Closed I)
                      (f : String)
                      (coh : inj꜀ (injₒ i SOpen) SClosed ≡ i)
                  → FileAx (FileLaws.eqOpenClose i getOCₒ getOC꜀ pₒ injₒ p꜀ inj꜀ f coh)
  ax-write-write  : ∀ (i : I) (getOC : ProjF I) (p : getOC i ≡ Open) (s₁ s₂ : String)
                  → FileAx (FileLaws.eqWriteWrite i getOC p s₁ s₂)
  ax-write-read   : ∀ (i : I) (getOC : ProjF I) (p : getOC i ≡ Open) (s : String)
                  → FileAx (FileLaws.eqWriteRead i getOC p s)
  ax-read-discard : ∀ (i : I) (getOC : ProjF I) (p : getOC i ≡ Open)
                  → FileAx (FileLaws.eqReadDiscard i getOC p)
  ax-read-write   : ∀ (i : I) (getOC : ProjF I) (p : getOC i ≡ Open)
                  → FileAx (FileLaws.eqReadWrite i getOC p)
  ax-read-read    : ∀ (i : I) (getOC : ProjF I) (p : getOC i ≡ Open)
                  → FileAx (FileLaws.eqReadRead i getOC p)

fileModel : Models {Σ = Full} ⦃ fFull ⦄ FileAx {C = Continuation} algD
fileModel _ (ax-open-close i gₒ g꜀ pₒ injₒ p꜀ inj꜀ f coh) =
  FileLaws.eqOpenClose-ok i gₒ g꜀ pₒ injₒ p꜀ inj꜀ f coh
fileModel _ (ax-write-write i g p s₁ s₂) = FileLaws.eqWriteWrite-ok i g p s₁ s₂
fileModel _ (ax-write-read i g p s)      = FileLaws.eqWriteRead-ok i g p s
fileModel _ (ax-read-discard i g p)      = FileLaws.eqReadDiscard-ok i g p
fileModel _ (ax-read-write i g p)        = FileLaws.eqReadWrite-ok i g p
fileModel _ (ax-read-read i g p)         = FileLaws.eqReadRead-ok i g p