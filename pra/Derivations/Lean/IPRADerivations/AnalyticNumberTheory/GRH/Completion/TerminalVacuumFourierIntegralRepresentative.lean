import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierShiftRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumIntegralCoordinateRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsIntegerCompanion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticSourceRows

/-! The cleared Fourier shift in the original trace argument has
coordinates obtained from the literal signed numerator of M·P² times
the chosen shifted vector. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierIntegralRepresentative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicRowsIntegerScalars (integerEntries denominator_congr)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalHorner (scalar_cancel scalar_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open RationalArithmetic (represents subst_represents multiply_guard)
open RationalIntegerNormalization (normalize subst_normalize normalize_unit_denominator normalize_preserves_value)
open RationalRepresentations (represents_multiply)
open RationalSignedCommonDenominator (represented_normalize)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open TerminalVacuumFourierShiftDenominator (denominator denominator_positive)
open TerminalVacuumFourierShiftRows (signedBody rationalBody powerRow sourceData represented_rows)
open TerminalVacuumIntegralCoordinateRows (scaled)
open TerminalVacuumRamanujanPolynomial (polynomial polynomial_at subst_polynomial)
open TerminalVacuumQuadraticSourceRows (scalarRow subst_scalarRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientBody (s : Bool) : PTm 2 := normalize ⟨(signedBody s).pos, (signedBody s).neg⟩ one

def rowBody (s : Bool) : PTm 2 := scalarRow (coefficientBody s)

def table (s : Bool) (P x : PTm n) := polynomial (rowBody s) (pred (phi P)) x

ipra_subst table [subst_polynomial,phi,subst_ap2,PTm.subst_pred]

@[simp] theorem coefficient_body_at (s : Bool) (i x : PTm n) :
    inst2 (coefficientBody s) i x = normalize ((signedBody s).val i x) one := by
  simp only [coefficientBody,inst2,ZB.val,subst_normalize,ZT.subst,one,PTm.subst_succ,PTm.subst_zero]

private theorem row_body_at (s : Bool) (i x : PTm n) :
    inst2 (rowBody s) i x = scalarRow (normalize ((signedBody s).val i x) one) := by
  simp only [rowBody,inst2,subst_scalarRow]
  rw [show Syn.subst ![i,x] (coefficientBody s) = inst2 (coefficientBody s) i x from rfl,coefficient_body_at]

private theorem phi_positive (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] phi P ≐ succ (pred (phi P)) := AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hP)

theorem row_at (s : Bool) (P x i : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] entry (table s P x) i ≐ scalarRow (normalize ((signedBody s).val (powerRow P i) x) one) := by
  have inside := lt_congr (.eqRefl _) (phi_positive P hP) hi
  simpa only [row_body_at,table,powerRow] using polynomial_at (rowBody s) (pred (phi P)) x i inside

theorem coefficient_at (s : Bool) (P x i : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] entry (entry (table s P x) i) zero ≐ normalize ((signedBody s).val (powerRow P i) x) one := by
  refine (entry_congr (row_at s P x i hP hi) (.eqRefl zero)).eqTrans ?_
  simpa only [scalarRow,inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,one] using
    (sequence_decode (Γ := Γ) (var 1) (x := normalize ((signedBody s).val (powerRow P i) x) one) (Common.one_le_succ zero))

theorem table_shape (s : Bool) (P x : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rowShape (table s P x) (phi P) zero := by
  unfold rowShape
  ipra_enter [hi] with [hP] using [subst_table,phi,subst_ap2,one]
  ipra_scope i sh Δ
  exact (congrFst (row_at s (sh P) (sh x) i hP hi)).eqTrans (Foundations.MasterCertificate.sequence_length _ _ _)

theorem table_integer (s : Bool) (P x : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] integerRows (table s P x) (phi P) zero := by
  unfold integerRows integerEntries
  ipra_enter [hi,hj] with [hP] using [subst_table,subst_entry,subst_denominatorOf,phi,subst_ap2,one]
  let S (u : PTm n) := Syn.shift (Syn.shift u)
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  have last := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hj) (zero_le j)
  have eq := (entry_congr (.eqRefl (entry (table s (S P) (S x)) i)) last).eqTrans
    (coefficient_at s (S P) (S x) i hP hi)
  exact (denominator_congr eq).eqTrans (normalize_unit_denominator _)

/-- The cleared scalar row equals the original rational coefficient
multiplied by the literal M·P² normalization. -/
theorem scaled_of_representation (a D : PTm n) (u : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (rep : Γ ⊢[PRAAx] represents a u D) :
    Γ ⊢[PRAAx] scaled D a ≐ normalize u one := by
  have prod := represents_multiply _ _ (ZT.ofNat D) u one D
    (normalize_preserves_value (Γ := Γ) _ _ (le_refl one)) rep
  have rep' : Γ ⊢[PRAAx] represents (scaled D a) u one :=
    scalar_cancel _ _ _ D hD (scalar_congr (.eqRefl _) (by ipra_lc) (.eqRefl _) prod)
  exact represented_normalize _ _ _ (le_refl one) (multiply_guard _ _) rep'

theorem original_scaled (s : Bool) (M P X G Z j i : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    let x := sourceData M P X G Z j
    Γ ⊢[PRAAx] entry (entry (table s P x) i) zero ≐ scaled (denominator M P)
      (inst2 (rationalBody s) (powerRow P i) x) := by
  intro x
  let k := powerRow P i
  have bound : Γ ⊢[PRAAx] lt k (phi P) :=
    lt_congr (.eqRefl _) (phi_positive P hP).eqSymm (Order.lt_succ_of_le (Common.monus_le_self _ _))
  have all := represented_rows s M P X (entry G j) Z (phi P) hM hP
  have h := all.allE k
  have rep : Γ ⊢[PRAAx] represents (inst2 (rationalBody s) k x) ((signedBody s).val k x) (denominator M P) := by
    apply Prf.impE _ bound
    simpa only [x,sourceData,Fm.subst_imp,subst_lt,subst_inst2,subst_represents,ZT.subst,ZB.val,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using h
  exact (coefficient_at s P x i hP hi).eqTrans (scaled_of_representation _ _ _ (denominator_positive M P hM hP) rep).eqSymm

#print axioms table_integer
#print axioms original_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierIntegralRepresentative
