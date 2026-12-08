module Unparameterized.Examples.SafeFileHandling where

open import Data.Unit    using (⊤; tt)
open import Data.Maybe   using (just; nothing)
open import Data.Product using (_,_)
open import Data.Nat     using (ℕ)
open import Data.Sum     using (inj₁; inj₂)
open import Level        using (lift)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Unparameterized.Core.Free
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Effects.Exception
open import Unparameterized.Core.EquationalTheory
open import Unparameterized.Combined.Algebra ℕ ⊤₁
open import Unparameterized.Combined.FileLaws ℕ ⊤₁
open import Unparameterized.Combined.Theory ℕ ⊤₁

-- T :: Theory fra 3.1
open EquivalentComputations CombAx

genF : ⊤₁ → Continuation
genF x = λ hd s m → (just x , s) , m

runF : Free Full ⊤₁ → FileCarrier
runF t = fold genF algD t (λ s m → (nothing , s) , m)

-- throw in body
program1 : Free Full ⊤₁
program1 =
  op (i₂ (i₂ (fopen "f"
    (op (i₁ (catch {A = ⊤}
      (λ j → op (i₂ (i₂ (fwrite "GoodMorning" (op (i₁ throw))))))
      (pure tt₁)
      (λ _ → op (i₂ (i₂ (fclose (pure tt₁)))))))
    >>= λ _ →
      op (i₂ (i₂ (fopen "ff"
        (op (i₂ (i₂ (fwrite "hello"
          (op (i₂ (i₂ (fclose (pure tt₁))))))))))))))))

-- end j tt in body
program2 : Free Full ⊤₁
program2 =
  op (i₂ (i₂ (fopen "f"
    (op (i₁ (catch {A = ⊤}
      (λ j → op (i₂ (i₂ (fwrite "GoodMorning" (op (i₁ (end j tt)))))))
      (pure tt₁)
      (λ _ → op (i₂ (i₂ (fclose (pure tt₁)))))))
    >>= λ _ →
      op (i₂ (i₂ (fopen "ff"
        (op (i₂ (i₂ (fwrite "hello"
          (op (i₂ (i₂ (fclose (pure tt₁))))))))))))))))

test-leak : runF program1 0 "init" ≡ ((just tt₁ , 0) , "hello")
test-leak = refl

test-good : runF program2 0 "init" ≡ ((just tt₁ , 0) , "hello")
test-good = refl

prog-two-writes : Free Full ⊤₁
prog-two-writes =
  op (i₂ (i₂ (fopen "f"
    (op (i₂ (i₂ (fwrite "Goodmorning"
      (op (i₂ (i₂ (fwrite "hello"
        (op (i₂ (i₂ (fclose (pure tt₁))))))))))))))))

prog-one-write : Free Full ⊤₁
prog-one-write =
  op (i₂ (i₂ (fopen "f"
    (op (i₂ (i₂ (fwrite "hello"
      (op (i₂ (i₂ (fclose (pure tt₁))))))))))))

equiv-writes : prog-two-writes ~ prog-one-write
equiv-writes =
  ~cong {m = op (i₂ (i₂ (fopen "f" (pure tt₁))))}
        ~refl
        (λ _ →
          ~cong {k = λ _ → op (i₂ (i₂ (fclose (pure tt₁))))}
                (~eq (inj₁ (inj₂ (inj₁ (inj₂ ax-write-write))))
                     (lift ("Goodmorning" , "hello")))
                (λ _ → ~refl))