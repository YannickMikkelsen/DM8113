module Parameterized.Combined.Theory (I : Set) (A : Set₁) where

open import Parameterized.Core.IndexedFree
open import Parameterized.Core.EquationalTheory
open import Parameterized.Effects.State
open import Parameterized.Effects.File
open import Parameterized.Effects.Exception
open import Parameterized.Combined.Algebra
open import Parameterized.Combined.StateLaws I A
open import Parameterized.Combined.FileLaws I A
open import Parameterized.Combined.TensorLaws I A
open import Parameterized.Combined.ExceptionLaws
open import Parameterized.Combined.InteractionTheory

open import Data.Sum using (_⊎_; inj₁; inj₂)

open CombinedAlgebra I A
open ExcLaws {I = I} StateFileSig ⦃ fSg ⦄ lawfulSg FileCarrier αD
open InteractionTheory I A
open Functor ⦃...⦄



variable
  Σ  : (I → I → Set₁) → (I → I → Set₁)
  C  : I → I → Set₁


-- Forening: Enten en lov i T₁ eller T₂
_∪_ : Theory Σ → Theory Σ → Theory Σ
(T₁ ∪ T₂) e = T₁ e ⊎ T₂ e

∪-model : ⦃ _ : Functor Σ ⦄ (T₁ T₂ : Theory Σ) 
        {alg : ∀ {a j} → Σ C a j → C a j}
        → Models T₁ alg 
        → Models T₂ alg 
        → Models (T₁ ∪ T₂) alg
∪-model T₁ T₂ m₁ m₂ e (inj₁ t) = m₁ e t
∪-model T₁ T₂ m₁ m₂ e (inj₂ t) = m₂ e t


UnionWith : Theory Σ → Theory Σ → Theory Σ → Theory Σ
UnionWith T₁ T₂ Comm = (T₁ ∪ T₂) ∪ Comm

UnionWith-model : ⦃ _ : Functor Σ ⦄ (T₁ T₂ Comm : Theory Σ)
          {alg : ∀ {a j} → Σ C a j → C a j}
        → Models T₁ alg → Models T₂ alg → Models Comm alg
        → Models (UnionWith T₁ T₂ Comm) alg
UnionWith-model T₁ T₂ Comm m₁ m₂ mc =
  ∪-model (T₁ ∪ T₂) Comm (∪-model T₁ T₂ m₁ m₂) mc

StateFile : Theory Full
StateFile = UnionWith StateAx FileAx CommSF

stateFileModel : Models {Σ = Full} ⦃ fFull ⦄ StateFile {C = Continuation} algD
stateFileModel = UnionWith-model ⦃ fFull ⦄ StateAx FileAx CommSF stateModel fileModel commSFModel

CombAx : Theory Full
CombAx = (ExcAx ∪ StateFile) ∪ InterAx

combModel : Models {Σ = Full} ⦃ fFull ⦄ CombAx {C = Continuation} algD
combModel =
  ∪-model ⦃ fFull ⦄ (ExcAx ∪ StateFile) InterAx
    (∪-model ⦃ fFull ⦄ ExcAx StateFile excModel stateFileModel)
    interModel

