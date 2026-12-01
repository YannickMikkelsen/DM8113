module Parameterized.Combined.ExcLaws (I : Set) (A : Set₁) where

open import Parameterized.Core.IndexedFree
open import Parameterized.Core.Lawful
open import Parameterized.Core.EquationalTheory
open import Parameterized.Effects.Exception
open import Parameterized.Combined.Algebra

open CombinedAlgebra I A

module ExcLawsTheory = ExcTheory StateFileSig ⦃ fSg ⦄ lawfulSg FileCarrier αD