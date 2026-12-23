import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerNormMagnitude
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsEulerRows

/-! A pointwise rational multiplier on the singleton rows suffices to scale the norm. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormEntries

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicRowsConstantBridge (rowList subst_rowList)
open CyclotomicRowsEulerRows (single_row_value)
open CyclotomicTowerNormColumns (multiple)
open CyclotomicTowerNormOrbit (scaled)
open GaussianPolynomialMonicCompanion (values_lookup)
open GaussianRationalHorner (subst_qmul)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (embed embed_multiply embed_equal scalarZero subst_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coeff (G i : PTm n) : PTm n := entry (entry G i) zero
ipra_subst coeff [PTm.subst_zero]

def scaledRows (G A f R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift f) ⟶ rationalEq (coeff (Syn.shift G) (var 0))
    (multiply (natCode (Syn.shift R)) (coeff (Syn.shift A) (var 0))))
ipra_subst scaledRows [Syn.subst_shift,Syn.shift_subst]

theorem coeff_value (G f i : PTm n) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] entry (rowList G f) i ≐ embed (coeff G i) :=
  (values_lookup _ _ _ _ hi).eqTrans (single_row_value G f i (embed scalarZero) hi)

theorem coeff_at (G A f R i : PTm n)
    (h : Γ ⊢[PRAAx] scaledRows G A f R) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] rationalEq (coeff G i) (multiply (natCode R) (coeff A i)) := by
  ipra_elim h at i with [hi] using [scaledRows,subst_rationalEq,subst_multiply,subst_natCode,subst_coeff]

theorem multiple_of_rows (G A f R : PTm n) (h : Γ ⊢[PRAAx] scaledRows G A f R) :
    Γ ⊢[PRAAx] multiple G A f R := by
  unfold multiple scaled
  ipra_enter [hi] with [h] using [subst_scaledRows,subst_rowList,subst_qmul,subst_natCode,subst_embed,subst_entry]
  exact (coeff_value _ _ _ hi).eqTrans ((embed_equal _ _ (coeff_at _ _ _ _ _ h hi)).eqTrans
    ((embed_multiply _ _).eqTrans (qmul_congr (.eqRefl _) (coeff_value _ _ _ hi).eqSymm)))

#print axioms coeff_value
#print axioms coeff_at
#print axioms multiple_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormEntries
