import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracySum

/-! The finite adjoint comparison tolerates errors divisible to the required order after applying the derivative weights. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open Valuation (pw_pos')
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open RationalSupMetric (denominatorOf numeratorOf)
open RationalArithmetic (add negative multiply represents subst_add subst_negative subst_multiply)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalAlgebra (add_congr negative_congr multiply_congr add_shuffle negative_add multiply_add
  multiply_negative multiply_associative multiply_commutative)
open RationalNormalForm (denominator_positive absolute_scale_right)
open SpreadCodedPAdicIntegrality (sDivisible subst_sDivisible sDivisible_add sDivisible_congr
  sDivisible_of_represents sDivisible_normalize sDivisible_multiply sDivisible_zero_exp
  sDivisible_congr_exp)
open private dvd_pw_cancel_of_not_dvd from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality
open TerminalJetChain (pairing tensor pulls first row_pair column_value)
open RationalFiniteFubini (column columnFirst column_sum_at)
open RationalSumLinearity (sum_homogeneous scaled_term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (L R : PTm 2) (Z : PTm 3) (Q : PTm 2)

def closeColumns (N M y c p k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    agreesAt (Syn.shift p) (Syn.shift k)
      (multiply (multiply (Syn.shift c) (inst2 Q (var 0) (Syn.shift y)))
        (inst2 R (var 0) (Syn.shift y)))
      (multiply (inst2 R (var 0) (Syn.shift y))
        (column (TerminalJetChain.first L Z) (var 0) (Syn.shift N) (Syn.shift y))))

theorem compare_columns (N M y c p k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] closeColumns L R Z Q N M y c p k) :
    Γ ⊢[PRAAx] agreesAt p k (multiply c (TerminalJetChain.pairing Q R M y))
      (columnFirst (TerminalJetChain.tensor L R Z) N M y) := by
  unfold TerminalJetChain.pairing
  refine agree_congr (sum_homogeneous _ _ _ _) (.eqRefl _) (agree_sum _ _ _ _ _ _ _ hp ?_)
  ipra_enter [hi] using [subst_pairT,subst_agreesAt]
  refine agree_congr (Prf.eqTrans (multiply_associative _ _ _) ?_)
    ((TerminalJetChain.column_value _ _ _ _ _ _).eqSymm.eqTrans (RationalFiniteFubini.column_sum_at _ _ _ _).eqSymm) (h.allOpen.wk.impE hi)
  refine Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm
  unfold RationalFiniteSum.term
  rw [TerminalJetChain.multiply_at]
  exact .eqRefl _

theorem compare_adjoint (P : PTm 2) (N M y c p k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (pull : Γ ⊢[PRAAx] pulls R Z P N M y)
    (h : Γ ⊢[PRAAx] closeColumns L R Z Q N M y c p k) :
    Γ ⊢[PRAAx] agreesAt p k (multiply c (TerminalJetChain.pairing Q R M y)) (TerminalJetChain.pairing L P N y) :=
  agree_congr (.eqRefl _) ((row_pair L R Z P N M y pull).eqTrans
    (RationalFiniteFubini.fubini _ _ _ _)).eqSymm (compare_columns _ _ _ _ _ _ _ _ _ _ hp h)

#print axioms compare_columns
#print axioms compare_adjoint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
