import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendKey

/-! Only the scalar may differ within a key class. Each record's
value appears at its exact key and is zero elsewhere. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (subst_sum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArithmetic (select subst_select select_zero select_one)
open TerminalJetExponential (add_zero_right multiply_zero_left multiply_zero_right)
open RationalAlgebra (add_congr add_commutative)
open RationalFiniteSum (sum_well_formed)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pack_factor (p R D J i G Z t : PTm n) :
    Γ ⊢[PRAAx] blendFactor p R D (packPower J i G Z t scalarZero) ≐
      powerFraction p R D J G Z i t := by
  unfold blendFactor
  ipra_rw [pack_indices,pack_grades,pack_values,pack_length,pack_extra] using [subst_powerFraction]

theorem key_factor (p R D v : PTm n) :
    Γ ⊢[PRAAx] blendFactor p R D (recordKey v) ≐ blendFactor p R D v :=
  pack_factor p R D (powerIndices v) (powerLength v) (powerGrades v) (powerValues v) (powerExtra v)

def keyScalar (v k : PTm n) :=
  select (eqb (recordKey v) k) scalarZero (powerScalar v)
ipra_subst keyScalar

def keyTerm (p R D v k : PTm n) :=
  multiply (keyScalar v k) (blendFactor p R D k)
ipra_subst keyTerm

theorem key_hit (p R D v : PTm n) :
    Γ ⊢[PRAAx] keyTerm p R D v (recordKey v) ≐ powerTerm p R D v :=
  multiply_congr (select_one _ scalarZero (powerScalar v) (eqb_of_eq (.eqRefl (recordKey v))))
    (key_factor p R D v)

theorem key_miss (p R D v k : PTm n) (h : Γ ⊢[PRAAx] neg (recordKey v ≐ k)) :
    Γ ⊢[PRAAx] keyTerm p R D v k ≐ scalarZero :=
  (multiply_congr (select_zero _ scalarZero (powerScalar v) (eqb_of_ne h)) (.eqRefl (blendFactor p R D k))).eqTrans (multiply_zero_left _)

#print axioms pack_factor
#print axioms key_factor
#print axioms key_hit
#print axioms key_miss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
