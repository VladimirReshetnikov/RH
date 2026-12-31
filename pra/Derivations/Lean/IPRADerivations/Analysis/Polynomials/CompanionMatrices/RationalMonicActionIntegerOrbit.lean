import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionDiagonal
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionResidue
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.PowerReductionIntegral

/-! # The integral companion orbit of a monic polynomial

Each entry of the table used by the monic action is a coefficient of
a reduced power of X. Its exponent may exceed the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows)
open GaussianMonicCyclicBasis (orbit orbit_zero orbit_succ subst_orbit)
open GaussianMonicShiftedOrbit (orbit_table_cell)
open GaussianPolynomialMonicCompanion (monicValues)
open GaussianPolynomialDeterminantTerms (cell)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero subst_embed subst_scalarZero)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open SourceCoefficientReductionIntegralCoefficients (integral_delta)
open SpreadNeighborIntegral (integer subst_integer)
open SpreadNeighborTraceReduction (integral subst_integral get pad difference transport)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem tail_integer (F m r : PTm n)
    (hF : Γ ⊢[PRAAx] integerRows F m zero) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] integer (entry (monicValues (matrix F m one) m (embed scalarZero)) (succ r)) :=
  transport (monic_tail_value F m r hr)
    (row_holds one F m r hF hr).andE₁

private def companionPower (F m j : PTm n) := orbit (matrix F m one) m zero (embed scalarZero) j

ipra_subst companionPower [subst_orbit,subst_matrix,subst_embed,subst_scalarZero]

private theorem power_initial (F m : PTm n) : Γ ⊢[PRAAx] integral (companionPower F m zero) m := by
  unfold integral
  ipra_enter [hi] using [subst_companionPower,subst_integer,subst_entry]
  ipra_scope i sh Δ
  exact transport (orbit_zero _ _ _ _ _ hi) (integral_delta (i+succ zero) (sh m))

private theorem power_advance (F m j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] integerRows F m zero)
    (ih : Γ ⊢[PRAAx] integral (companionPower F m j) m) :
    Γ ⊢[PRAAx] integral (companionPower F m (succ j)) m := by
  unfold integral
  ipra_enter [hr] with [hm,hF,ih] using
    [subst_companionPower,subst_integer,subst_entry,subst_integral,subst_integerRows]
  ipra_scope r sh Δ
  exact transport (orbit_succ _ _ _ _ _ _ hm (embedded_row_shape (sh F) (sh m) zero) hr)
    (difference (pad ih _) (get ih hm) (tail_integer _ _ _ hF hr))

private theorem integral_power (F m j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] integerRows F m zero) :
    Γ ⊢[PRAAx] integral (companionPower F m j) m := by
  ipra_binduct j using [subst_integral,subst_companionPower]
  · exact power_initial _ _
  · ipra_step [ih] with [hm,hF] using [subst_integral,subst_companionPower,subst_integerRows]
    exact power_advance _ _ _ hm hF ih

theorem action_orbit_integer (F m j r b : PTm n)
    (hF : Γ ⊢[PRAAx] integerRows F m zero)
    (hr : Γ ⊢[PRAAx] lt r m) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] integer (cell (actionOrbit F m j) r b) :=
  transport (orbit_table_cell (matrix F m one) m zero (embed scalarZero) m j r b hr hb)
    (get (integral_power F m _ (le_trans (Common.one_le_succ r) hr) hF) hr)

#print axioms tail_integer
#print axioms action_orbit_integer

end LeanProofs.IPRA.Analysis.RationalMonicAction
