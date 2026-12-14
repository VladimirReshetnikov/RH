import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalStack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalPlaces

/-! Compute the signed residual directly from the chosen rational norm.
This fixes one row before the price mesh is formed. At a prime a separate
local decomposition can bound its value without entering the program. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul)
open PolynomialBisection (zle_congr zle_refl)
open Products (fact)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalOriginalPrimeExponent (SourceData)
open Primes (prime)
open Valuation (isP isP_01 isP_of_prime prime_of_isP)
open FactorVector (subst_isP)
open RationalPrimeValuation (value subst_value)
open TerminalGainPrice (at_variable)
open private shifted from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantReplication

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valuationClearing (z : SourceData) (h : PTm 1) :=
  h*(z.baseLogDen*z.baseLogDen)

def valuationAt (z : SourceData) (Q h r : PTm 1) (p y : PTm n) :=
  let Z := scalarAt z.baseLogDen y
  valuationFee (Z*Z) (fact (scalarAt z.far y)) (scalarAt h y) (scalarAt r y)
    (scalarAt z.lifts y) (inst2 (principal z) p y) (inst2 z.signed.neg p y)
    (value p (scalarAt Q y))

/-- The two arguments of the program are the prime and the generator. -/
def valuationRow (z : SourceData) (Q h r : PTm 1) : ZB :=
  let d := valuationAt z Q h r (var 0 : PTm 2) (var 1)
  ⟨isP (var 0)*d.pos,isP (var 0)*d.neg⟩

private theorem read_row (z : SourceData) (Q h r : PTm 1) (p y : PTm n) :
    (valuationRow z Q h r).val p y =
      ⟨isP p*(valuationAt z Q h r p y).pos,isP p*(valuationAt z Q h r p y).neg⟩ := by
  have e : ZT.subst ![p,y] (valuationAt z Q h r (var 0 : PTm 2) (var 1)) =
      valuationAt z Q h r p y := by
    simp only [valuationAt,valuationFee,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,subst_value,
      subst_inst2,subst_scalarAt,PTm.subst_mul,fact,subst_ap2,PTm.subst_zero,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  have mask : inst2 (isP (var 0)) p y = isP p := by
    simp only [inst2,subst_isP,Syn.subst_var,Matrix.cons_val_zero]
  rw [← e]
  simp only [valuationRow,ZB.val,inst2_mul,mask]
  rfl

theorem valuation_row_at (z : SourceData) (Q h r : PTm 1) (p y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] ZT.eq ((valuationRow z Q h r).val p y) (valuationAt z Q h r p y) := by
  rw [read_row]
  have atBit (x : PTm n) : Γ ⊢[PRAAx] isP p*x ≐ x :=
    (congrMul (isP_of_prime hp) (.eqRefl x)).eqTrans (one_mul x)
  exact congrAdd (atBit _) (atBit _).eqSymm

theorem valuation_row_off_prime (z : SourceData) (Q h r : PTm 1) (p y : PTm n)
    (hp : Γ ⊢[PRAAx] neg (prime p)) :
    let d := (valuationRow z Q h r).val p y
    Γ ⊢[PRAAx] d.pos ≐ zero ⋏ d.neg ≐ zero := by
  dsimp only
  rw [read_row]
  have bit : Γ ⊢[PRAAx] isP p ≐ zero :=
    .orE (isP_01 p) Prf.hyp0 (.botE _ (hp.wk.impE (prime_of_isP Prf.hyp0)))
  exact .andI (mul_eq_zero_of_left bit) (mul_eq_zero_of_left bit)

theorem principal_at_valuation (z : SourceData) (Q h r : PTm 1) (p y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] principalAt z (valuationRow z Q h r) (valuationClearing z h) h r p (scalarAt Q y) y := by
  have clear : scalarAt (valuationClearing z h) y =
      scalarAt h y*(scalarAt z.baseLogDen y*scalarAt z.baseLogDen y) := by
    simp only [valuationClearing,scalarAt,PTm.subst_mul]
  unfold principalAt
  rw [clear]
  apply principal_of_fee
  exact zle_congr rfl (ZT.toZ_eq (valuation_row_at z Q h r p y hp)).symm (zle_refl _)

variable {Δ : List (Fm PTm 1)}

theorem principal_valuation_row (z : SourceData) (Q h r p : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) :
    Δ ⊢[PRAAx] principalAt z (valuationRow z Q h r) (valuationClearing z h) h r p Q (var 0) := by
  simpa only [at_variable] using principal_at_valuation z Q h r p (var 0) hp

theorem principal_places_valuation (z : SourceData) (Q h r N : PTm 1) :
    Δ ⊢[PRAAx] principalPlaces z (valuationRow z Q h r) (valuationClearing z h) h r Q N := by
  unfold principalPlaces
  ipra_enter [_hi,hp]
  simpa only [shifted,Syn.shift] using principal_at_valuation z Q h r (var 0) (var 1) hp

theorem valuation_row_le_stack (z : SourceData) (Q h r p : PTm 1) (k e t g : ZT 1)
    (hp : Δ ⊢[PRAAx] prime p)
    (hv : Δ ⊢[PRAAx] zle (g + ZT.ofNat two*(ZT.ofNat (h*r)*k-e-t)) (value p Q)) :
    let H := z.baseLogDen*z.baseLogDen
    Δ ⊢[PRAAx] zle ((valuationRow z Q h r).val p (var 0))
      (stackFee H (fact z.far) h r z.lifts (inst2 (principal z) p (var 0))
        (inst2 z.signed.neg p (var 0)) k e t g) := by
  have row := valuation_row_at z Q h r p (var 0) hp
  simp only [valuationAt,at_variable] at row
  exact zle_congr (ZT.toZ_eq row).symm rfl (valuation_fee_le_stack _ _ _ _ _ _ _ _ _ _ _ _ hv)

#print axioms valuation_row_at
#print axioms valuation_row_off_prime
#print axioms principal_at_valuation
#print axioms principal_valuation_row
#print axioms principal_places_valuation
#print axioms valuation_row_le_stack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
