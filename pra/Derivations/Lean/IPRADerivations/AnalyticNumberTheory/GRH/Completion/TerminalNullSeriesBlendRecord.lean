import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendBody
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesCoefficient

/-! Change the rational scalar of a power record while preserving
every occurrence, including the selected last coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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
variable {n : ℕ} {Γ : List (Fm PTm n)}

def reweight (v c : PTm n) :=
  packPower (powerIndices v) (powerLength v) (powerGrades v) (powerValues v) (powerExtra v) c
ipra_subst reweight

def blendFactor (p R D v : PTm n) :=
  powerFraction p R D (powerIndices v) (powerGrades v) (powerValues v) (powerLength v) (powerExtra v)
ipra_subst blendFactor

theorem reweight_term (p R D v c : PTm n) :
    Γ ⊢[PRAAx] powerTerm p R D (reweight v c) ≐ multiply c (blendFactor p R D v) :=
  pack_term _ _ _ _ _ _ _ _ _

def keepsSlots (u v : PTm n) :=
  powerLength u ≐ powerLength v ⋏ powerIndices u ≐ powerIndices v ⋏
    powerGrades u ≐ powerGrades v ⋏ powerValues u ≐ powerValues v
ipra_subst keepsSlots

theorem reweight_slots (u v c : PTm n) (h : Γ ⊢[PRAAx] u ≐ reweight v c) :
    Γ ⊢[PRAAx] keepsSlots u v := by
  ipra_rw [h] using [subst_keepsSlots]
  exact .andI (pack_length _ _ _ _ _ _) (.andI (pack_indices _ _ _ _ _ _)
    (.andI (pack_grades _ _ _ _ _ _) (pack_values _ _ _ _ _ _)))

theorem reweight_scalar (u v c : PTm n) (h : Γ ⊢[PRAAx] u ≐ reweight v c) :
    Γ ⊢[PRAAx] powerScalar u ≐ c := by
  ipra_rw [h] using [subst_powerScalar]
  exact pack_scalar _ _ _ _ _ _

theorem same_picks (p u v j : PTm n) (h : Γ ⊢[PRAAx] keepsSlots u v) :
    Γ ⊢[PRAAx] picked p (powerIndices u) (powerGrades u) j ≐ picked p (powerIndices v) (powerGrades v) j ⋏
      picked p (powerIndices u) (powerValues u) j ≐ picked p (powerIndices v) (powerValues v) j := by
  ipra_rw [h.andE₂.andE₁,h.andE₂.andE₂.andE₁,h.andE₂.andE₂.andE₂] using [subst_picked]
  exact .andI (.eqRefl _) (.eqRefl _)

#print axioms reweight_term
#print axioms reweight_slots
#print axioms reweight_scalar
#print axioms same_picks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
