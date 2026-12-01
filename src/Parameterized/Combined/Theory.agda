module Parameterized.Combined.Theory (I : Set) (A : Set₁) where

open import Parameterized.Core.IndexedFree
open import Parameterized.Core.EquationalTheory
open import Parameterized.Combined.Algebra
open import Parameterized.Combined.StateLaws I A
open import Parameterized.Combined.FileLaws I A
open import Parameterized.Combined.TensorLaws I A
open import Parameterized.Combined.ExcLaws I A

open CombinedAlgebra I A

StateFile : Theory Full
StateFile = StateAx ⊗⟨ CommSF ⟩ FileAx

stateFileModel : Models {Σ = Full} ⦃ fFull ⦄ StateFile {C = C} algD
stateFileModel = ⊗-model ⦃ fFull ⦄ StateAx FileAx CommSF stateModel fileModel commSFModel

CombAx : Theory Full
CombAx = E.ExcAx ∪ StateFile

combModel : Models {Σ = Full} ⦃ fFull ⦄ CombAx {C = C} algD
combModel = ∪-model ⦃ fFull ⦄ E.ExcAx StateFile E.excModel stateFileModel