module Parameterized.Examples.SafeFileHandling where

open import Data.Maybe using (just; nothing)
open import Data.Unit using (⊤; tt)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Bool using (Bool; true; false)
open import Parameterized.Core.IndexedFree
open import Parameterized.Effects.File
open import Parameterized.Combined.Algebra
open import Parameterized.Combined.FileLaws
open import Parameterized.Effects.Exception
import Parameterized.Combined.Theory
open import Parameterized.Core.EquationalTheory
open import Parameterized.Effects.State


FileStatus : Set
FileStatus = FStatus

getStatus : ProjF FileStatus
getStatus s = s

openFile : InjF FileStatus Open FileStatus
openFile _ SOpen = Open

closeFile : InjF FileStatus Closed FileStatus
closeFile _ SClosed = Closed

open CombinedAlgebra FileStatus ⊤₁
open FileLaws FileStatus ⊤₁
open Parameterized.Combined.Theory FileStatus ⊤₁
open EquivalentComputations ⦃ fFull ⦄ CombAx

_>>==_ : ∀ {A B : Set₁} {i j k} → Free Full A i j → (A → Free Full B j k) → Free Full B i k
_>>==_ = _>>=_ ⦃ fFull ⦄

-- det der kommer efter catch (filen er lukket)
rest : ⊤₁ → Free Full ⊤₁ Closed Closed
rest _ =
  op (i₂ (i₂ (fopen getStatus refl openFile "ff"
    (op (i₂ (i₂ (fwrite getStatus refl "hello"
      (op (i₂ (i₂ (fclose getStatus refl closeFile (pure tt₁))))))))))))

-- handleren matcher på tilstanden: i Open lukker den filen
handler : (s : FileStatus) → Free Full ⊤₁ s Closed
handler Open   = op (i₂ (i₂ (fclose getStatus refl closeFile (pure tt₁))))
handler Closed = pure tt₁



-- throw i kroppen: handleren skal lukke filen i Open
program1 : Free Full ⊤₁ Closed Closed
program1 =
  op (i₂ (i₂ (fopen getStatus refl openFile "f"
    (op (i₁ (catch {k = Open} {A = ⊤}
       (λ j → op (i₂ (i₂ (fwrite getStatus refl "GoodMorning" (op (i₁ throw))))))
       handler
       (λ _ → op (i₂ (i₂ (fclose (getStatus) refl closeFile (pure tt₁)))))))
     >>== rest))))

-- end j tt i kroppen
program2 : Free Full ⊤₁ Closed Closed
program2 =
  op (i₂ (i₂ (fopen getStatus refl openFile "f"
    (op (i₁ (catch {k = Open} {A = ⊤}
       (λ j → op (i₂ (i₂ (fwrite getStatus refl "GoodMorning" (op (i₁ (end j tt)))))))
       (handler)
       (λ _ → op (i₂ (i₂ (fclose getStatus refl closeFile (pure tt₁)))))))
     >>== rest))))

-- Den lækkende handler kan IKKE skrives:
--   (λ s → pure tt₁)                       kræver s ≡ Closed for alle s
--   (λ s → op (… fopen getStatus {!!} …))     kræver getStatus s ≡ Closed for alle s

test-throw : runD program1 "" ≡ ((just tt₁ , Closed) , "hello")
test-throw = refl

test-good : runD program2 "" ≡ ((just tt₁ , Closed) , "hello")
test-good = refl


prog-two-writes : Free Full ⊤₁ Closed Closed
prog-two-writes =
  op (i₂ (i₂ (fopen getStatus refl openFile "f"
    (op (i₂ (i₂ (fwrite getStatus refl "Goodmorning"
      (op (i₂ (i₂ (fwrite getStatus refl "hello"
        (op (i₂ (i₂ (fclose getStatus refl closeFile (pure tt₁))))))))))))))))

prog-one-write : Free Full ⊤₁ Closed Closed
prog-one-write =
  op (i₂ (i₂ (fopen getStatus refl openFile "f"
    (op (i₂ (i₂ (fwrite getStatus refl "hello"
      (op (i₂ (i₂ (fclose getStatus refl closeFile (pure tt₁))))))))))))

equiv-writes : prog-two-writes ~ prog-one-write
equiv-writes =
  ~cong { m = op (i₂ (i₂ (fopen getStatus refl openFile "f" (pure tt₁))))} ~refl (λ _ →
    ~cong {k = λ _ → op (i₂ (i₂ (fclose getStatus refl closeFile (pure tt₁))))}
      (~eq (inj₁ (inj₂ (inj₁ (inj₂ (ax-write-write Open getStatus refl "Goodmorning" "hello"))))) tt₁)
          (λ _ → ~refl))