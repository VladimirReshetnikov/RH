import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernelAdjoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialCharge

/-! A determinant factor extracted from the polynomial side of the
transpose substitution gives exactly the same factor on the jet. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open RationalSumLinearity (scaled_term sum_homogeneous)
open RationalFiniteFubini (columnFirst column_sum_at)
open RationalIntegerNormalization (normalize)
open RationalPrimeValuation (ratio)
open TerminalJetExponential (rationalJet directionIdentity)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (L R : PTm 2) (K : PTm 3)

export LeanProofs.IPRA.Analysis.RationalKernel
  (value_eq sum_eq first second tensor first_at second_at row_value column_value
   pairing subst_pairing pulls pushes multiply_at row_pair column_pair adjoint
   covariant covariant_column adjoint_scale)

def weighted (c : PTm 2) (V : ZB) : PTm 2 :=
  normalize (ZT.ofNat c*(⟨V.pos,V.neg⟩ : ZT 2)) one

def scale (p D d r w U : PTm n) := multiply (ratio p (quo (d+r) D+w) zero) U
ipra_subst scale [RationalPrimeValuation.subst_ratio]

theorem jet_direction (P Q c : PTm 2) (V : ZB) (N M y p D d r w U : PTm n)
    (a : Γ ⊢[PRAAx] pulls R K P N M y)
    (b : Γ ⊢[PRAAx] covariant (weighted c V) K Q N M y (scale p D d r w U)) :
    Γ ⊢[PRAAx] directionIdentity p D d r w U (pairing Q R M y) (rationalJet c P V N y) :=
  value_eq ((adjoint_scale _ _ _ _ _ _ _ _ _ a b).eqTrans (multiply_associative _ _ _))

#print axioms jet_direction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
