module Unparameterized.Combined.Theory (S : Set) (A : Set₁) where

open import Unparameterized.Core.Free
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Effects.Exception
open import Unparameterized.Core.EquationalTheory
open import Unparameterized.Combined.Algebra S A
open import Unparameterized.Combined.StateLaws S A
open import Unparameterized.Combined.FileLaws S A
open import Unparameterized.Combined.TensorLaws S A
open import Unparameterized.Combined.ExcLaws S A

open Functor ⦃...⦄

StateFile : Theory Full
StateFile = StateAx ⊗⟨ CommSF ⟩ FileAx

stateFileModel : Models StateFile {C = Continuation} algD
stateFileModel = ⊗-model StateAx FileAx CommSF stateModel fileModel commSFModel

CombAx : Theory Full
CombAx = ExcAx ∪ StateFile

-- combModel : Models CombAx {C = Continuation} algD
-- combModel = ∪-model ExcAx StateFile excModel stateFileModel