import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeValuationBound
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PairedOrders

/-! # Two local evaluations with a common ramification index

After clearing denominators by c the error c/2^ℓ can exceed one.
Keep the full error through cancellation of the ramification index,
and charge it once through the weighted dyadic estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 790000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open RationalPrimeValuation (value)
open RationalProductValues (subst_pairedOrder)
open Primes (prime)
open RationalProductValues (pairedOrder paired_value)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p q ℓ c H i E : PTm n} {a x y : ZT n}

theorem allowance_of_evaluation (hi : Γ ⊢[PRAAx] le one i)
    (hE : Γ ⊢[PRAAx] le one E)
    (eval : Γ ⊢[PRAAx] zle (ZT.ofNat (E*i)*a) (x-y))
    (cap : Γ ⊢[PRAAx] zle (ZT.ofNat (pw two ℓ)*(x-y))
      (ZT.ofNat (E*c*(pw two ℓ*val ℓ H+one)))) :
    Γ ⊢[PRAAx] allowanceAt ℓ c H a := by
  apply PolynomialBisection.zle_scale_cancel (Common.one_le_mul _ _ hE hi)
  ipra_zle 𝔞 (pw two ℓ)*zsl eval + zsl cap + 𝔞 (E*c*(pw two ℓ*val ℓ H+one))*sl hi

def eitherCap (ℓ q p e E c : PTm n) (x y : ZT n) :=
  zle (ZT.ofNat (pw two ℓ)*(x-y))
      (ZT.ofNat (E*c*(pw two ℓ*(e*val ℓ (pred q))+one))) ⋎
  zle (ZT.ofNat (pw two ℓ)*(x-y))
      (ZT.ofNat (E*c*(pw two ℓ*(e*val ℓ (pred p))+one)))

theorem allowance_of_pair {e : PTm n} (hl : Γ ⊢[PRAAx] prime ℓ)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] le one i) (hE : Γ ⊢[PRAAx] le one E)
    (eval : Γ ⊢[PRAAx] zle (ZT.ofNat (E*i)*a) (x-y))
    (cap : Γ ⊢[PRAAx] eitherCap ℓ q p e E c x y) :
    Γ ⊢[PRAAx] allowanceAt ℓ c (pairedOrder q p e) a := by
  apply allowance_of_evaluation hi hE eval
  have eq := paired_value e hl hq hp
  unfold eitherCap at cap
  ipra_cases cap as [u,v] with [eq]
  · ipra_zle zsl u + 𝔞 (E*c*pw two ℓ*e*val ℓ (pred p)) with 𝔞 (E*c*pw two ℓ)*natEq eq
  · ipra_zle zsl v + 𝔞 (E*c*pw two ℓ*e*val ℓ (pred q)) with 𝔞 (E*c*pw two ℓ)*natEq eq

/-- Programs are read at the slot and the pair consisting of the
prime and the common parameter. -/
structure Evaluation where
  E : PTm 2
  i : PTm 2
  x : ZB
  y : ZB

namespace Evaluation

variable (d : Evaluation)

def reads (ℓ q p e c j z : PTm n) (a : ZT n) :=
  let arg := pairT ℓ z
  let r := inst2 d.i j arg
  let E := inst2 d.E j arg
  let x := d.x.val j arg
  let y := d.y.val j arg
  le one r ⋏ le one E ⋏ zle (ZT.ofNat (E*r)*a) (x-y) ⋏ eitherCap ℓ q p e E c x y

theorem read_bound {e j z : PTm n}
    (hl : Γ ⊢[PRAAx] prime ℓ)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] d.reads ℓ q p e c j z a) :
    Γ ⊢[PRAAx] allowanceAt ℓ c (pairedOrder q p e) a :=
  allowance_of_pair hl hq hp h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂

def tests (t : PTm 2) (q p e m N c : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶ prime (var 0) ⟶
      d.reads (var 0) (scalarAt q (var 2)) (scalarAt p (var 2))
        (scalarAt e (var 2)) (scalarAt c (var 2)) (var 1) (var 2)
        (-value (var 0) (inst2 t (var 1) (pairT (var 0) (var 2))))))

theorem local_tests {Δ : List (Fm PTm 1)} {q p e c m N : PTm 1} {t : PTm 2}
    (hq : Δ ⊢[PRAAx] le two q) (hp : Δ ⊢[PRAAx] le two p)
    (h : Δ ⊢[PRAAx] d.tests t q p e m N c) :
    Δ ⊢[PRAAx] localAllowance t m N c (pairedOrder q p e) := by
  unfold localAllowance
  ipra_enter_only [_row,_range,isPrime]
  simp only [scalarAt,subst_pairedOrder]
  exact d.read_bound isPrime (row_lower m 2 hq).wk2 (row_lower m 2 hp).wk2
    (step_of_all (step1_of_all h))

end Evaluation

#print axioms allowance_of_evaluation
#print axioms allowance_of_pair
#print axioms Evaluation.local_tests

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
