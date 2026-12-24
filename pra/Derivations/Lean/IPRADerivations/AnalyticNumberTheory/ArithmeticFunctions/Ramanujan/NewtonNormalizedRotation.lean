import IPRADerivations.Algebra.FiniteAlgebra.CyclicAction
import IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVectorShift
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonNormalizedEndpoints
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonNormalizedShift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderPower
import IPRADerivations.Core.OrderTactics

/-! # A shift by one on the residue vector

The last entry of the binomial transform moves to index zero.
Only in degree zero does this introduce a basis vector. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (sequence sequence_decode subst_sequence entry entry_congr subst_entry)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (add_congr add_commutative add_associative)
open RationalArithmetic (add)
open RationalBinomial (transform transform_guard)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalNormalForm (normalize_fixed_point)
open RationalSignedInteger (natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i a : PTm n}

private def component : PTm 2 := value (fstT (var 1)) (sndT (var 1)) (var 0)

def vector (N m : PTm n) := sequence component N (pairT N m)
ipra_subst vector [subst_sequence,subst_pairT]

def vectors : PTm 2 := vector (var 1) (var 0)

theorem vector_at (m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (vector N m) i ≐ value N m i := by
  refine (sequence_decode component hi).eqTrans ?_
  ipra_eval! [component,subst_value]

theorem vectors_at (N m : PTm n) :
    Γ ⊢[PRAAx] inst2 vectors m N ≐ vector N m := by
  ipra_eval! [vectors,subst_vector]

def turn (N m : PTm n) := phaseVector N one (binomialVector vectors N m N)
ipra_subst turn [subst_phaseVector,subst_binomialVector]

theorem transform_at (m : PTm n) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] entry (binomialVector vectors N m N) a ≐ transform family m (pairT N a) := by
  refine binomial_vector_at vectors family N m N _ a ha ?_
  ipra_bind j _hj with [ha] shifting [N,a] using [subst_pairT]
  exact ipra_chain [family_at N' j a', ← vector_at j ha, ← entry_congr (vectors_at N' j) (.eqRefl a')]

theorem turn_at (m : PTm n) (hn : Γ ⊢[PRAAx] le two N) (ha : Γ ⊢[PRAAx] lt a N)
    (hi : Γ ⊢[PRAAx] rem (succ a) N ≐ i) :
    Γ ⊢[PRAAx] entry (turn N m) i ≐ transform family m (pairT N a) := by
  have step : Γ ⊢[PRAAx] one+a ≐ succ a := by ipra_ring
  have eq := (congrAp2 remF step (.eqRefl N)).eqTrans hi
  exact ipra_chain [entry_congr (.eqRefl _) eq.eqSymm,
    cyclic_basis_rotation N one _ a hn ha,
    RationalDivision.recode_eq_of_rationalEq (RationalDivision.rationalEq_of_eq (transform_at m ha)),
    normalize_fixed_point _ (transform_guard _ _ _)]

private theorem rotate (m : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hi : Γ ⊢[PRAAx] i ≐ succ (pred i)) (hb : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] value N m i ≐ add (bias N m) (entry (turn N m) (rem i N)) := by
  have eq : Γ ⊢[PRAAx] value N m i ≐ value N m (succ (pred i)) := by
    ipra_congr_app value [.eqRefl N,.eqRefl m,hi] using [subst_value]
  exact ipra_chain [eq, value_succ m _ (le_trans Common.one_le_two hn),
    ← add_congr (.eqRefl _) (turn_at m hn (lt_of_lt_of_le (Common.pred_lt hi) hb)
      (congrAp2 remF hi.eqSymm (.eqRefl N)))]

private theorem at_end (m : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] value N m N ≐ add (bias N m) (entry (turn N m) zero) :=
  (rotate m hn (Common.pos_of_two_le hn) (le_refl N)).eqTrans
    (add_congr (.eqRefl _) (entry_congr (.eqRefl _) (OrderPower.rem_self_eq hn)))

private theorem away (m : PTm n) (hn : Γ ⊢[PRAAx] le two N) (hi : Γ ⊢[PRAAx] lt i N)
    (nz : Γ ⊢[PRAAx] neg (i ≐ zero)) :
    Γ ⊢[PRAAx] value N m i ≐ add (bias N m) (entry (turn N m) i) :=
  (rotate m hn (Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero nz)) (le_of_lt hi)).eqTrans
    (add_congr (.eqRefl _) (entry_congr (.eqRefl _)
      (Division.div_mod_of_lt (Common.pos_of_two_le hn) hi).andE₂))

theorem vector_succ (m : PTm n) (hn : Γ ⊢[PRAAx] le two N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (vector N (succ m)) i ≐
      add (bias N (succ m)) (entry (turn N (succ m)) i) := by
  refine (vector_at _ hi).eqTrans ?_
  ipra_cases eq_or_ne i zero as [z,nz] with [hn,hi]
  · ipra_rw [z] using [subst_value,subst_entry,RationalArithmetic.subst_add]
    exact (endpoint_succ m (le_trans Common.one_le_two hn)).eqSymm.eqTrans (at_end _ hn)
  · exact away _ hn hi nz

theorem vector_zero (hn : Γ ⊢[PRAAx] le two N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (vector N zero) i ≐ add (bias N zero)
      (entry (rationalAdd N (rationalBasis N zero) (turn N zero)) i) := by
  refine (vector_at _ hi).eqTrans (Prf.eqTrans ?_
    (add_congr (.eqRefl _) (rational_add_at _ _ _ _ hi)).eqSymm)
  ipra_cases eq_or_ne i zero as [z,nz] with [hn,hi]
  · have b : _ ⊢[PRAAx] entry (rationalBasis N zero) i ≐ scalarOne :=
      (rational_basis_at _ _ _ hi).eqTrans (natCode_congr (eqb_of_eq z))
    have v : (i ≐ zero) :: Γ ⊢[PRAAx] value N zero i ≐ value N zero zero := by
      ipra_congr_app value [.eqRefl N,.eqRefl zero,z] using [subst_value]
    exact ipra_chain [v, endpoint_zero (le_trans Common.one_le_two hn),
      add_congr (at_end zero hn) (.eqRefl _), add_associative _ _ _,
      add_congr (.eqRefl _) (add_commutative _ _),
      ← add_congr (.eqRefl _) (add_congr b (entry_congr (.eqRefl _) z))]
  · have b : _ ⊢[PRAAx] entry (rationalBasis N zero) i ≐ scalarZero :=
      (rational_basis_at _ _ _ hi).eqTrans (natCode_congr (eqb_of_ne nz))
    exact ipra_chain [away _ hn hi nz,
      ← RationalDivision.add_recode_right _ _,
      ← add_congr (.eqRefl _) (RationalDivision.add_zero_left _),
      ← add_congr (.eqRefl _) (add_congr b (.eqRefl _))]

#print axioms vector_at
#print axioms vectors_at
#print axioms transform_at
#print axioms turn_at
#print axioms vector_succ
#print axioms vector_zero

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
