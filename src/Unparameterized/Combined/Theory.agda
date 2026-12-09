module Unparameterized.Combined.Theory (S : Set) (A : Set₁) where

open import Data.Sum using (_⊎_; inj₁; inj₂)

open import Unparameterized.Core.Free
open import Unparameterized.Core.Lawful
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Effects.Exception
open import Unparameterized.Core.EquationalTheory
open import Unparameterized.Combined.Algebra S A
open import Unparameterized.Combined.StateLaws S A
open import Unparameterized.Combined.FileLaws S A
open import Unparameterized.Combined.TensorLaws S A
open import Unparameterized.Combined.ExceptionLaws S A
open import Unparameterized.Combined.InteractionTheory S A

open Functor ⦃...⦄
open ExcLaws StateFileSig lawfulSg FileCarrier αD

_∪_ : {Σ : Set₁ → Set₁} → Theory Σ → Theory Σ → Theory Σ
(T₁ ∪ T₂) e = T₁ e ⊎ T₂ e

∪-model : {Σ : Set₁ → Set₁} ⦃ _ : Functor Σ ⦄ (T₁ T₂ : Theory Σ) {C : Set₁}
          {alg : Σ C → C}
        → Models T₁ alg → Models T₂ alg → Models (T₁ ∪ T₂) alg
∪-model T₁ T₂ m₁ m₂ e (inj₁ t) = m₁ e t
∪-model T₁ T₂ m₁ m₂ e (inj₂ t) = m₂ e t

UnionWith : {Σ : Set₁ → Set₁} → Theory Σ → Theory Σ → Theory Σ → Theory Σ
UnionWith T₁ T₂ Comm = (T₁ ∪ T₂) ∪ Comm

UnionWith-model : {Σ : Set₁ → Set₁} ⦃ _ : Functor Σ ⦄ (T₁ T₂ Comm : Theory Σ) {C : Set₁}
          {alg : Σ C → C}
        → Models T₁ alg → Models T₂ alg → Models Comm alg
        → Models (UnionWith T₁ T₂ Comm) alg
UnionWith-model T₁ T₂ Comm m₁ m₂ mc =
  ∪-model (T₁ ∪ T₂) Comm (∪-model T₁ T₂ m₁ m₂) mc

StateFile : Theory Full
StateFile = UnionWith StateAx FileAx CommSF

stateFileModel : Models StateFile {C = Continuation} algD
stateFileModel = UnionWith-model StateAx FileAx CommSF stateModel fileModel commSFModel

CombAx : Theory Full
CombAx = (ExcAx ∪ StateFile) ∪ InterAx

combModel : Models CombAx {C = Continuation} algD
combModel =
  ∪-model (ExcAx ∪ StateFile) InterAx
    (∪-model ExcAx StateFile excModel stateFileModel)
    interModel