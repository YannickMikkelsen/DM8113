module Parameterized.Combined.ExceptionLaws where

open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Data.Product using (_×_; _,_)
open import Level using (suc; zero; Lift; lift)

open import Parameterized.Core.IndexedFree
open import Parameterized.Core.Lawful
open import Parameterized.Core.EquationalTheory
open import Parameterized.Effects.Exception
open import Parameterized.Effects.State
open import Parameterized.Effects.File
open Functor ⦃...⦄


module ExcLaws {I : Set}
               (Σ : (I → I → Set₁) → (I → I → Set₁)) ⦃ fΣ : Functor Σ ⦄
               (L : Lawful Σ)
               (D : I → Set₁)
               (αD : ∀ {a j} → Σ (λ i _ → D i) a j → D a) where

  open Gen Σ L D αD
  open Lawful L

 ----------------------------------------------------------------------
  -- Kerne-ligninger for catch, end og throw
  -- Catch-End: catch (λ ℓ → end ℓ x) h k' ≡ k' x

  eq-Catch-End : ∀ {i j} (X : Set) → Equation S (X × Hd j × Kont X i j) ⊥₁ i j
  eq-Catch-End {i} X =
      (λ { (x , hd , kt) → op (i₁ (catch {k = i} {A = X}
                                    (λ ℓ → op (i₁ (end ℓ x))) hd kt)) })
    ≐ (λ { (x , hd , kt) → kt x })

  eq-Catch-End-ok : ∀ {i j} X → respects {Σ = S} {C = C} {j = j} algE (eq-Catch-End {i} {j} X)
  eq-Catch-End-ok X gen (x , hd , kt) = refl

  -- Catch-Throw: catch (λ _ → throw) h k' ≡ h

  eq-Catch-Throw : ∀ {i k j} (X : Set) → Equation S (Hd j × Kont X k j) ⊥₁ i j
  eq-Catch-Throw {i} {k} X =
      (λ { (hd , kt) → op (i₁ (catch {k = k} {A = X} (λ _ → op (i₁ throw)) hd kt)) })
    ≐ (λ { (hd , kt) → hd i })

  eq-Catch-Throw-ok : ∀ {i k j} X → respects {Σ = S} {C = C} {j = j} algE (eq-Catch-Throw {i} {k} {j} X)
  eq-Catch-Throw-ok X gen (hd , kt) = refl

  -- End-Through: catch (λ _ → end ℓ x) h k' ≡ end ℓ x

  Γ₃ : Set → I → Set₁
  Γ₃ X i = J i X × X

  eq-End-Through : ∀ {i k j} (X : Set) → Equation S (Γ₃ X i × Hd j × Kont X k j) ⊥₁ i j
  eq-End-Through {k = k} X =
      (λ { ((ℓ , x) , hd , kt) → op (i₁ (catch {k = k} {A = X}
                                          (λ _ → op (i₁ (end ℓ x))) hd kt)) })
    ≐ (λ { ((ℓ , x) , hd , kt) → op (i₁ (end ℓ x)) })

  eq-End-Through-ok : ∀ {i k j} X → respects {Σ = S} {C = C} {j = j} algE (eq-End-Through {i} {k} {j} X)
  eq-End-Through-ok X gen ((ℓ , x) , hd , kt) = refl


----------------------------------------------------------------------
-- Hjælpelemmaer
  -- fold gennem en Σ-operation under bind
  fold-op₂ : ∀ {B R : Set₁} {i k j : I}
               (gen : B → C j j) (f : R → Free S B k j)
               (x : Σ (Free S R) i k) (hd : (s : I) → D s)
           → F gen (op (i₂ x) >>=S f) hd
           ≡ αD (fmap {X = Free S R} {Y = Dc} {j = k} {j' = j}
                   (λ {a} t → F gen (t >>=S f) hd) x)
  fold-op₂ {B} {R} {i} {k} {j} gen f x hd = cong αD
    (trans (fmap-∘ {X = Free S B} {Y = C} {Z = Dc} {j = j} {j' = j} {j'' = j}
                   (λ {a} m → m hd) (λ {a} t → F gen t)
                   (fmap {X = Free S R} {Y = Free S B} {j = k} {j' = j}
                         (λ {a} m → m >>=S f) x))
           (fmap-∘ {X = Free S R} {Y = Free S B} {Z = Dc} {j = k} {j' = j} {j'' = j}
                   (λ {a} t → F gen t hd)
                   (λ {a} m → m >>=S f) x))

  -- Operationer og naturlighed med vilkårligt start- og slutindeks
  OpT : Set → I → I → Set₂
  OpT B s n = ∀ {K : I → I → Set₁} {j} → (B → K n j) → Σ K s j

  -- Natural
  NaturalAt : (B : Set) (s n : I) → OpT B s n → Set₂
  NaturalAt B s n o =
    ∀ {K L : I → I → Set₁} {j}
      (f : ∀ {a} → K a j → L a j) (c : B → K n j)
    → fmap {X = K} {Y = L} {j = j} {j' = j} f (o {K} {j} c)
      ≡ o {L} {j} (λ b → f {n} (c b))

  -- fold-o: F gen (op (i₂ (o c))) hd ≡ αD (o (λ b → F gen (c b) hd))
  module Op {B : Set} {s n : I} (o : OpT B s n) (nat : NaturalAt B s n o) where

    fold-o : ∀ {V : Set₁} {j : I}
               (gen : V → C j j)
               (c : B → Free S V n j) (hd : (x : I) → D x)
           → F gen (op (i₂ (o {Free S V} {j} c))) hd
             ≡ αD (o {Dc} {j} (λ b → F gen (c b) hd))
    fold-o {V} {j} gen c hd =
      trans (cong αD (fmap-∘ {X = Free S V} {Y = C} {Z = Dc}
                             {j = j} {j' = j} {j'' = j}
                             (λ {a} m → m hd)
                             (λ {a} t → F gen t)
                             (o {Free S V} {j} c)))
            (cong αD (nat {K = Free S V} {L = Dc} {j = j}
                          (λ {a} t → F gen t hd) c))




----------------------------------------------------------------------
  -- Fortsættelser til Catch-Bind

  -- kT X kt: fortsættelsen "k'" anvendt på en Lift X
  kT : ∀ {k j} (X : Set) → Kont X k j → Lift (suc zero) X → Free S ⊥₁ k j
  kT X kt (lift x) = kt x

  -- "p >>= end ℓ" som fortsættelse
  K1 : ∀ {k j} (X : Set) → (X → D k) → Lift (suc zero) X → Free S ⊥₁ k j
  K1 {k} X ℓ (lift x) = op (i₁ (end {k = k} {A = X} ℓ x))

  -- det hop, som algE giver catch-kroppen: a ↦ ⟦kt a⟧ hd
  ℓ₀ : ∀ {k j} (X : Set) → (⊥₁ → C j j) → Kont X k j → ((s : I) → D s) → X → D k
  ℓ₀ X gen kt hd a = F gen (kt a) hd

----------------------------------------------------------------------
  -- Bind-lovene. p, h, k er Free-programmer i Γ; fortsættelsen er kt i Γ.

  -- End-Bind: end ℓ x >>= f ≡ end ℓ x
  Γ₄ : Set → I → Set₁
  Γ₄ W i = J i W × W

  eq-Bind-lovene : ∀ {i k j} (X W : Set) → Equation S (Γ₄ W i × Kont X k j) ⊥₁ i j
  eq-Bind-lovene X W =
      (λ { ((ℓ , x) , kt) → op (i₁ (end ℓ x)) >>=S kT X kt })
    ≐ (λ { ((ℓ , x) , kt) → op (i₁ (end ℓ x)) })

  eq-Bind-lovene-ok : ∀ {i k j} X W → respects {Σ = S} {C = C} {j = j} algE (eq-Bind-lovene {i} {k} {j} X W)
  eq-Bind-lovene-ok X W gen ((ℓ , x) , kt) = refl

  -- Throw-Bind: throw >>= f ≡ throw
  eq-Throw-Bind : ∀ {i k j} (X : Set) → Equation S (Kont X k j) ⊥₁ i j
  eq-Throw-Bind X =
      (λ kt → op (i₁ throw) >>=S kT X kt)
    ≐ (λ _ → op (i₁ throw))

  eq-Throw-Bind-ok : ∀ {i k j} X → respects {Σ = S} {C = C} {j = j} algE (eq-Throw-Bind {i} {k} {j} X)
  eq-Throw-Bind-ok X gen kt = refl

  -- Catch-Distr: catch p h k >>= f ≡ catch (λ ℓ → p ℓ >>= f) (λ s → h s >>= f) (λ a → k a >>= f)
  Γ₆ : Set → Set → I → I → I → Set₁
  Γ₆ X W i k m = (J m W → Free S (Lift (suc zero) X) i k)
               × ((s : I) → Free S (Lift (suc zero) X) s k)
               × (W → Free S (Lift (suc zero) X) m k)

  eq-Catch-Distr : ∀ {i k m j} (X W : Set) → Equation S (Γ₆ X W i k m × Kont X k j) ⊥₁ i j
  eq-Catch-Distr {m = m} X W =
      (λ { ((p , h , k) , kt) → op (i₁ (catch {A = W} p h k)) >>=S kT X kt })
    ≐ (λ { ((p , h , k) , kt) →
            op (i₁ (catch {k = m} {A = W}
                          (λ ℓ → p ℓ >>=S kT X kt)
                          (λ s → h s >>=S kT X kt)
                          (λ a → k a >>=S kT X kt))) })

  eq-Catch-Distr-ok : ∀ {i k m j} X W → respects {Σ = S} {C = C} {j = j} algE (eq-Catch-Distr {i} {k} {m} {j} X W)
  eq-Catch-Distr-ok X W gen ((p , h , k) , kt) = refl

  ----------------------------------------------------------------------
  -- NoPure / WF. Handleren er (s : I) → …, og alle børn har samme slutindeks j.

  {-# NO_POSITIVITY_CHECK #-}
  data NoPure {R : Set₁} : ∀ {i j} → Free S R i j → Set₁ where
    np-throw : ∀ {i j} → NoPure {i = i} {j = j} (op (i₁ throw))
    np-end   : ∀ {k j} {W : Set} (ℓ : J k W) (y : W)
             → NoPure {i = k} {j = j} (op (i₁ (end ℓ y)))
    np-op    : ∀ {i j} (x : Σ (Free S R) i j) → All NoPure x → NoPure (op (i₂ x))
    np-catch : ∀ {i j k} {W : Set}
                 (p : J k W → Free S R i j) (h : (s : I) → Free S R s j)
                 (c : W → Free S R k j)
             → (∀ ℓ → NoPure (p ℓ)) → (∀ s → NoPure (h s)) → (∀ a → NoPure (c a))
             → NoPure (op (i₁ (catch p h c)))

  {-# NO_POSITIVITY_CHECK #-}
  data WF {R : Set₁} : ∀ {i j} → Free S R i j → Set₁ where
    wf-pure  : ∀ {i} (y : R) → WF {i = i} {j = i} (pure y)
    wf-throw : ∀ {i j} → WF {i = i} {j = j} (op (i₁ throw))
    wf-end   : ∀ {k j} {W : Set} (ℓ : J k W) (y : W)
             → WF {i = k} {j = j} (op (i₁ (end ℓ y)))
    wf-op    : ∀ {i j} (x : Σ (Free S R) i j) → All WF x → WF (op (i₂ x))
    wf-catch : ∀ {i j k} {W : Set}
                 (p : J k W → Free S R i j) (h : (s : I) → Free S R s j)
                 (c : W → Free S R k j)
             → (∀ ℓ → NoPure (p ℓ)) → (∀ s → WF (h s)) → (∀ a → WF (c a))
             → WF (op (i₁ (catch p h c)))


  ----------------------------------------------------------------------
  -- NoPure-led: fortsættelsen kører aldrig i kroppen

  {-# TERMINATING #-}
  np-bind : ∀ {B R : Set₁} {i k j : I}
              (gen : B → C j j) (f₁ f₂ : R → Free S B k j)
              {q : Free S R i k}
          → NoPure q
          → F gen (q >>=S f₁) ≡ F gen (q >>=S f₂)
  np-bind gen f₁ f₂ np-throw      = refl
  np-bind gen f₁ f₂ (np-end ℓ y)  = refl
  np-bind {j = j} gen f₁ f₂ (np-op x nx)  =
    funext (λ hd →
      trans (fold-op₂ gen f₁ x hd)
      (trans (cong (αD {j = j}) (all-cong NoPure
                        (λ {a} t → F gen (t >>=S f₁) hd)
                        (λ {a} t → F gen (t >>=S f₂) hd)
                        x nx
                        (λ {a} t nt → cong (ap hd {j = j}) (np-bind gen f₁ f₂ nt))))
                        -- (λ {a} t nt → cong (ap hd) (np-bind gen f₁ f₂ nt))))
             (sym (fold-op₂ gen f₂ x hd))))
  np-bind gen f₁ f₂ (np-catch b h c nb nh nc) =
    funext (λ hd →
      cong₃ (λ Bv Hv Kv → Bv (λ x → Kv x hd) (λ s → Hv s hd))
            (funext (λ ℓ → np-bind gen f₁ f₂ (nb ℓ)))
            (funext (λ s → np-bind gen f₁ f₂ (nh s)))
            (funext (λ a → np-bind gen f₁ f₂ (nc a))))
  ----------------------------------------------------------------------
  -- Catch-Bind: catch (λ ℓ → p >>= end ℓ) (λ s → throw) k' ≡ p >>= k'   (p veldannet)

 
  record WFTerm (X : Set) (i k : I) : Set₁ where
    constructor wft
    field
      term : Free S (Lift (suc zero) X) i k
      wf   : WF term

  {-# TERMINATING #-}
  main : ∀ {k j} (X : Set) (gen : ⊥₁ → C j j) (kt : Kont X k j)
           {i : I} {p : Free S (Lift (suc zero) X) i k}
       → WF p → ∀ (hd : (s : I) → D s)
       → F gen (p >>=S K1 X (ℓ₀ X gen kt hd)) hd
       ≡ F gen (p >>=S kT X kt) hd
  main X gen kt (wf-pure (lift y)) hd = refl
  main X gen kt wf-throw           hd = refl
  main X gen kt (wf-end ℓ y)       hd = refl
  main X gen kt (wf-op x wx)       hd =
    trans (fold-op₂ gen (K1 X (ℓ₀ X gen kt hd)) x hd)
    (trans (cong αD (all-cong WF
                      (λ {a} t → F gen (t >>=S K1 X (ℓ₀ X gen kt hd)) hd)
                      (λ {a} t → F gen (t >>=S kT X kt) hd)
                      x wx
                      (λ {a} t wt → main X gen kt wt hd)))
           (sym (fold-op₂ gen (kT X kt) x hd)))
  main X gen kt (wf-catch b h c nb wh wk) hd =
    cong₃ (λ Bv Jv Hv → Bv Jv Hv)
          (funext (λ ℓ → np-bind gen (K1 X (ℓ₀ X gen kt hd)) (kT X kt) (nb ℓ)))
          (funext (λ a → main X gen kt (wk a) hd))
          (funext (λ s → main X gen kt (wh s) hd))

  eq-Catch-Bind : ∀ {i k j} (X : Set) → Equation S (WFTerm X i k × Kont X k j) ⊥₁ i j
  eq-Catch-Bind {k = k} X =
      (λ { (wft p _ , kt) →
            op (i₁ (catch {k = k} {A = X}
                          (λ ℓ → p >>=S K1 X ℓ)
                          (λ s → op (i₁ throw))
                          kt)) })
    ≐ (λ { (wft p _ , kt) → p >>=S kT X kt })

  eq-Catch-Bind-ok : ∀ {i k j} X → respects {Σ = S} {C = C} {j = j} algE (eq-Catch-Bind {i} {k} {j} X)
  eq-Catch-Bind-ok X gen (wft p wf , kt) = funext (λ hd → main X gen kt wf hd)

 

  ----------------------------------------------------------------------
  -- Interaktionslove: catch-op, throw-op og end-op for en vilkårlig operation o
  module Inter (B : Set) (i n m j : I)
               (o : OpT B i n)
               (nat : NaturalAt B i n o)
               (X : Set) where

    open Op {B} {i} {n} o nat 

    -- Miljø for Catch-Op: h (fra enhver s), k' (fra m₀), m ℓ b (fra n₀)
    Mm : Set₁
    Mm = J m X → B → Free S ⊥₁ n j

    -- Catch-Op: catch (λ ℓ → o (λ b → m ℓ b)) h k' ≡ o (λ b → catch (λ ℓ → m ℓ b) h k')
    catch-op : Equation S (Hd j × Kont X m j × Mm) ⊥₁ i j
    catch-op =
        (λ { (hd , kt , mm) →
              op (i₁ (catch {k = m} {A = X}
                            (λ ℓ → op (i₂ (o (λ b → mm ℓ b)))) hd kt)) })
      ≐ (λ { (hd , kt , mm) →
              op (i₂ (o (λ b → op (i₁ (catch {i = n} {k = m} {A = X}
                                             (λ ℓ → mm ℓ b) hd kt))))) })


    catch-op-ok : respects {Σ = S} {C = C} {j = j} algE catch-op
    catch-op-ok gen (hd0 , kt , mm) = funext (λ hd →
      trans
        (fold-o gen (λ b → mm (λ x → F gen (kt x) hd) b)
                      (λ s → F gen (hd0 s) hd))
        (sym (fold-o gen
               (λ b → op (i₁ (catch {i = n} {k = m} {A = X}
                                 (λ ℓ → mm ℓ b) hd0 kt)))
               hd)))

    -- Throw-Op: throw >>= (λ _ → o f) ≡ throw
    throw-op : Equation S (B → Free S ⊥₁ n j) ⊥₁ i j
    throw-op =
        (λ ff → op (i₁ throw)
                  >>=S (λ (_ : Lift (suc zero) X) → op (i₂ (o (λ b → ff b)))))
      ≐ (λ _ → op (i₁ throw))

    throw-op-ok : respects {Σ = S} {C = C} {j = j} algE throw-op
    throw-op-ok gen ff = refl


    -- End-Op: end ℓ x >>= (λ _ → o f) ≡ end ℓ x
    Γ₉ : Set → Set₁
    Γ₉ W = J i W × W

    end-op : (W : Set) → Equation S (Γ₉ W × (B → Free S ⊥₁ n j)) ⊥₁ i j
    end-op W =
        (λ { ((ℓ , x) , ff) →
              op (i₁ (end ℓ x))
                >>=S (λ (_ : Lift (suc zero) X) → op (i₂ (o (λ b → ff b)))) })
      ≐ (λ { ((ℓ , x) , ff) → op (i₁ (end ℓ x)) })

    end-op-ok : ∀ W → respects {Σ = S} {C = C} {j = j} algE (end-op W)
    end-op-ok W gen ((ℓ , x) , ff) = refl


  castOp : ∀ {B s n n'} → n ≡ n' → OpT B s n → OpT B s n'
  castOp refl o = o

  castNat : ∀ {B s n n'} {o : OpT B s n} (e : n ≡ n')
          → NaturalAt B s n o → NaturalAt B s n' (castOp e o)
  castNat refl nat = nat

  module Comm (B₁ B₂ : Set) (i p₁ p₂ q j : I)
              (o₁  : OpT B₁ i p₁) (n₁  : NaturalAt B₁ i p₁ o₁)
              (o₂  : OpT B₂ p₁ q) (n₂  : NaturalAt B₂ p₁ q  o₂)
              (o₂' : OpT B₂ i p₂) (n₂' : NaturalAt B₂ i p₂ o₂')
              (o₁' : OpT B₁ p₂ q) (n₁' : NaturalAt B₁ p₂ q  o₁')
              (commD : ∀ (u : B₁ → B₂ → D q)
                     → αD (o₁  {Dc} {j} (λ a₁ → αD (o₂  {Dc} {j} (λ a₂ → u a₁ a₂))))
                     ≡ αD (o₂' {Dc} {j} (λ a₂ → αD (o₁' {Dc} {j} (λ a₁ → u a₁ a₂))))) where

    module O₁  = Op o₁  n₁
    module O₂  = Op o₂  n₂
    module O₂' = Op o₂' n₂'
    module O₁' = Op o₁' n₁'

    -- fortsættelsen kt a₁ a₂ starter i q og ender i j₀
    eqComm : Equation S (B₁ → B₂ → Free S ⊥₁ q j) ⊥₁ i j
    eqComm =
      (λ kt → op (i₂ (o₁ (λ a₁ → op (i₂ (o₂ (λ a₂ → kt a₁ a₂)))))))
      ≐ (λ kt → op (i₂ (o₂' (λ a₂ → op (i₂ (o₁' (λ a₁ → kt a₁ a₂)))))))

    eqComm-ok : respects {Σ = S} {C = C} {j = j} algE eqComm
    eqComm-ok gen kt = funext (λ hd →
      trans (O₁.fold-o gen (λ a₁ → op (i₂ (o₂ (λ a₂ → kt a₁ a₂)))) hd)
      (trans (cong (λ u → αD (o₁ {Dc} {j} u))
                   (funext (λ a₁ → O₂.fold-o gen (λ a₂ → kt a₁ a₂) hd)))
      (trans (commD (λ a₁ a₂ → F gen (kt a₁ a₂) hd))
      (trans (cong (λ u → αD (o₂' {Dc} {j} u))
                   (funext (λ a₂ → sym (O₁'.fold-o gen (λ a₁ → kt a₁ a₂) hd))))
             (sym (O₂'.fold-o gen (λ a₂ → op (i₂ (o₁' (λ a₁ → kt a₁ a₂)))) hd))))))

  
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


-- module InterTheory (I : Set) (A : Set₁) where

--   open CombinedAlgebra I A
--   open Interactions

--   data InterAx : ∀ {i j : I} {Γ R : Set₁} → Equation Full Γ R i j → Set₁ where
--     -- get
--     ax-catch-get   : ∀ {a : Set} (proj : ProjL I a) i m j X
--                     → InterAx (IGet.catch-op proj i m j X)
--     ax-throw-get   : ∀ {a : Set} (proj : ProjL I a) i m j X
--                     → InterAx (IGet.throw-op proj i m j X)
--     ax-end-get     : ∀ {a : Set} (proj : ProjL I a) i m j X W
--                     → InterAx (IGet.end-op proj i m j X W)

--     -- put
--     ax-catch-put    : ∀ {a : Set} (inj : InjL I a I) v i m j X
--                     → InterAx (IPut.catch-op inj v i m j X)
--     ax-throw-put    : ∀ {a : Set} (inj : InjL I a I) v i m j X
--                     → InterAx (IPut.throw-op inj v i m j X)
--     ax-end-put      : ∀ {a : Set} (inj : InjL I a I) v i m j X W
--                     → InterAx (IPut.end-op inj v i m j X W)

--     -- fopen
--     ax-catch-fopen  : ∀ getOC i (p : getOC i ≡ Closed) injₒ f m j X
--                     → InterAx (IFopen.catch-op getOC i p injₒ f m j X)
--     ax-throw-fopen  : ∀ getOC i (p : getOC i ≡ Closed) injₒ f m j X
--                     → InterAx (IFopen.throw-op getOC i p injₒ f m j X)
--     ax-end-fopen    : ∀ getOC i (p : getOC i ≡ Closed) injₒ f m j X W
--                     → InterAx (IFopen.end-op getOC i p injₒ f m j X W)

--     -- fread
--     ax-catch-fread  : ∀ getOC i (p : getOC i ≡ Open) m j X
--                     → InterAx (IFread.catch-op getOC i p m j X)
--     ax-throw-fread  : ∀ getOC i (p : getOC i ≡ Open) m j X
--                     → InterAx (IFread.throw-op getOC i p m j X)
--     ax-end-fread    : ∀ getOC i (p : getOC i ≡ Open) m j X W
--                     → InterAx (IFread.end-op getOC i p m j X W)

--     -- fwrite
--     ax-catch-fwrite : ∀ getOC i (p : getOC i ≡ Open) s m j X
--                     → InterAx (IFwrite.catch-op getOC i p s m j X)
--     ax-throw-fwrite : ∀ getOC i (p : getOC i ≡ Open) s m j X
--                     → InterAx (IFwrite.throw-op getOC i p s m j X)
--     ax-end-fwrite   : ∀ getOC i (p : getOC i ≡ Open) s m j X W
--                     → InterAx (IFwrite.end-op getOC i p s m j X W)

--     -- fclose
--     ax-catch-fclose : ∀ getOC i (p : getOC i ≡ Open) injc m j X
--                     → InterAx (IFclose.catch-op getOC i p injc m j X)
--     ax-throw-fclose : ∀ getOC i (p : getOC i ≡ Open) injc m j X
--                     → InterAx (IFclose.throw-op getOC i p injc m j X)
--     ax-end-fclose   : ∀ getOC i (p : getOC i ≡ Open) injc m j X W
--                     → InterAx (IFclose.end-op getOC i p injc m j X W)

--   interModel : Models {Σ = Full} ⦃ fFull ⦄ InterAx {C = Continuation} algD
--   interModel _ (ax-catch-get proj i m j X)    = IGet.catch-op-ok proj i m j X
--   interModel _ (ax-throw-get proj i m j X)    = IGet.throw-op-ok proj i m j X
--   interModel _ (ax-end-get proj i m j X W)    = IGet.end-op-ok proj i m j X W

--   interModel _ (ax-catch-put inj v i m j X)    = IPut.catch-op-ok inj v i m j X
--   interModel _ (ax-throw-put inj v i m j X)    = IPut.throw-op-ok inj v i m j X
--   interModel _ (ax-end-put inj v i m j X W)    = IPut.end-op-ok inj v i m j X W

--   interModel _ (ax-catch-fopen getOC i p injₒ f m j X)  = IFopen.catch-op-ok getOC i p injₒ f m j X
--   interModel _ (ax-throw-fopen getOC i p injₒ f m j X)  = IFopen.throw-op-ok getOC i p injₒ f m j X
--   interModel _ (ax-end-fopen getOC i p injₒ f m j X W)  = IFopen.end-op-ok getOC i p injₒ f m j X W

--   interModel _ (ax-catch-fread getOC i p m j X)   = IFread.catch-op-ok getOC i p m j X
--   interModel _ (ax-throw-fread getOC i p m j X)   = IFread.throw-op-ok getOC i p m j X
--   interModel _ (ax-end-fread getOC i p m j X W)   = IFread.end-op-ok getOC i p m j X W

--   interModel _ (ax-catch-fwrite getOC i p s m j X) = IFwrite.catch-op-ok getOC i p s m j X
--   interModel _ (ax-throw-fwrite getOC i p s m j X) = IFwrite.throw-op-ok getOC i p s m j X
--   interModel _ (ax-end-fwrite getOC i p s m j X W) = IFwrite.end-op-ok getOC i p s m j X W

--   interModel _ (ax-catch-fclose getOC i p injc m j X) = IFclose.catch-op-ok getOC i p injc m j X
--   interModel _ (ax-throw-fclose getOC i p injc m j X) = IFclose.throw-op-ok getOC i p injc m j X
--   interModel _ (ax-end-fclose getOC i p injc m j X W) = IFclose.end-op-ok getOC i p injc m j X W