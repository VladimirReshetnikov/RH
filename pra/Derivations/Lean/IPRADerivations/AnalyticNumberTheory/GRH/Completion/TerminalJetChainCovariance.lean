import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainAdjoint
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

def covariant (Q : PTm 2) (N M y c : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    column (first L K) (var 0) (Syn.shift N) (Syn.shift y) ≐
      multiply (Syn.shift c) (inst2 Q (var 0) (Syn.shift y)))

theorem covariant_column (Q : PTm 2) (N M y c : PTm n)
    (h : Γ ⊢[PRAAx] covariant L K Q N M y c) :
    Γ ⊢[PRAAx] columnFirst (tensor L R K) N M y ≐ multiply c (pairing Q R M y) := by
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  refine (column_sum_at _ _ _ _).eqTrans ((column_value _ _ _ _ _ _).eqTrans ?_)
  refine (multiply_commutative _ _).eqTrans ?_
  refine (multiply_congr (h.allOpen.wk.impE hi) (.eqRefl _)).eqTrans ?_
  refine (multiply_associative _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm
  unfold RationalFiniteSum.term
  rw [multiply_at]
  exact .eqRefl _

theorem adjoint_scale (P Q : PTm 2) (N M y c : PTm n)
    (a : Γ ⊢[PRAAx] pulls R K P N M y)
    (b : Γ ⊢[PRAAx] covariant L K Q N M y c) :
    Γ ⊢[PRAAx] pairing L P N y ≐ multiply c (pairing Q R M y) :=
  (row_pair L R K P N M y a).eqTrans
    ((RationalFiniteFubini.fubini _ _ _ _).eqTrans (covariant_column L R K Q N M y c b))

def weighted (c : PTm 2) (V : ZB) : PTm 2 :=
  normalize (ZT.ofNat c*(⟨V.pos,V.neg⟩ : ZT 2)) one

def scale (p D d r w U : PTm n) := multiply (ratio p (quo (d+r) D+w) zero) U
ipra_subst scale [RationalPrimeValuation.subst_ratio]

theorem jet_direction (P Q c : PTm 2) (V : ZB) (N M y p D d r w U : PTm n)
    (a : Γ ⊢[PRAAx] pulls R K P N M y)
    (b : Γ ⊢[PRAAx] covariant (weighted c V) K Q N M y (scale p D d r w U)) :
    Γ ⊢[PRAAx] directionIdentity p D d r w U (pairing Q R M y) (rationalJet c P V N y) :=
  value_eq ((adjoint_scale _ _ _ _ _ _ _ _ _ a b).eqTrans (multiply_associative _ _ _))

#print axioms covariant_column
#print axioms adjoint_scale
#print axioms jet_direction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
