import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalWeightedExchange
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms
import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.BindTactic

/-! # Correlations for multiplication of residue indices

The matrix with entry V[ij mod N] is symmetric. Exchanging the outer
and inner weights preserves its weighted sum, so every family of
vanishing row tests also annihilates the correlations with any W. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.RationalResidueCorrelation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr subst_entry)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (scalarZero)
open RationalFiniteFubini (row subst_row rowSumBody row_sum_at)
open RationalFiniteSum (sum)
open GaussianRationalFubini (rowBody row_entry)
open RationalWeightedFubini (weighted weighted_row)
open RationalWeightedExchange (sameColumn exchange_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def params (N V x : PTm n) := pairT (pairT N V) x
ipra_subst params [subst_pairT]

def grid (f : PTm 2) : PTm 3 :=
  let p : PTm 3 := fstT (var 2)
  multiply (entry (sndT p) (rem (var 0 * var 1) (fstT p)))
    (inst2 f (var 1) (sndT (var 2)))

theorem grid_at (f : PTm 2) (N V x i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (grid f) i j (params N V x) ≐
      multiply (entry V (rem (i*j) N)) (inst2 f j x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,params N V x] (grid f) ≐ _
  simp only [grid,params,subst_multiply,subst_inst2,subst_entry,rem,subst_ap2,
    PTm.subst_mul,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val]
  have h := fst_pair (Γ := Γ) (pairT N V) x
  exact multiply_congr (entry_congr h.sndE (congrAp2 remF (.eqRefl (i*j)) h.fstE))
    (congrInst2 f (.eqRefl j) (snd_pair (pairT N V) x))

/-- The test ∑ⱼ V[ij mod N] f(j,x). -/
def applyRow (f : PTm 2) (N V i x : PTm n) := row (grid f) i N (params N V x)
ipra_subst applyRow [subst_row,subst_params]

theorem applyRow_at (f : PTm 2) (N V i x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody (grid f)) j (pairT i (params N V x)) ≐
      multiply (entry V (rem (i*j) N)) (inst2 f j x) :=
  (row_entry (grid f) i j (params N V x)).eqTrans (grid_at f N V x i j)

def entries : PTm 2 := entry (var 1) (var 0)

theorem entries_at (W j : PTm n) : inst2 entries j W = entry W j := by
  simp only [inst2,entries,subst_entry,Syn.subst_var,Matrix.cons_val]

/-- The correlation ∑ₐ W[a] V[ua mod N]. -/
def correlation (N W V u : PTm n) := applyRow entries N V u W
ipra_subst correlation [subst_applyRow]

theorem correlation_at (N W V u a : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody (grid entries)) a (pairT u (params N V W)) ≐
      multiply (entry W a) (entry V (rem (u*a) N)) := by
  have t := applyRow_at (Γ := Γ) entries N V u W a
  rw [entries_at] at t
  exact t.eqTrans (multiply_commutative _ _)

def payload (N w V x : PTm n) := pairT N (pairT (params N V w) x)
ipra_subst payload [subst_pairT,subst_params]

def body (f h : PTm 2) := rowSumBody (weighted (grid h) f)

theorem body_at (f h : PTm 2) (N w V x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (body f h) i (payload N w V x) ≐
      multiply (inst2 f i x) (applyRow h N V i w) :=
  ipra_chain [row_sum_at (weighted (grid h) f) i N (pairT (params N V w) x),
    weighted_row (grid h) f i N (params N V w) x, multiply_commutative _ _]

/-- Exchange arbitrary weights on the two indices, even for raw rational codes. -/
theorem exchange (f h : PTm 2) (N w V x : PTm n) :
    Γ ⊢[PRAAx] sum (body f h) N (payload N w V x) ≐
      sum (body h f) N (payload N x V w) := by
  refine exchange_rows (grid h) (grid f) f h N N (params N V w) (params N V x) x w ?_
  unfold sameColumn
  ipra_bind j _hj, i _hi shifting [N,V,x,w] using
    [subst_params,subst_multiply,subst_inst2,subst_inst3]
  exact ipra_chain [
    multiply_congr (.eqRefl _) (grid_at h N' V' w' i j),
    multiply_congr (.eqRefl _) (multiply_congr
      (entry_congr (.eqRefl V') (congrAp2 remF (mul_comm i j) (.eqRefl N'))) (.eqRefl _)),
    ← multiply_associative _ _ _, multiply_commutative _ _,
    multiply_congr (.eqRefl _) (multiply_commutative _ _),
    ← multiply_congr (.eqRefl _) (grid_at f N' V' x' j i)]

theorem weighted_zero (f : PTm 2) (N W V x : PTm n)
    (tests : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      applyRow f (Syn.shift N) (Syn.shift V) (var 0) (Syn.shift x) ≐ scalarZero)) :
    Γ ⊢[PRAAx] sum (body f entries) N (payload N W V x) ≐ scalarZero := by
  refine (exchange f entries N W V x).eqTrans (RationalSumZero.sum_of_zero _ _ _ ?_)
  ipra_bind a ha shifting [N,W,V,x] using [subst_payload]
  exact ipra_chain [body_at entries f N' x' V' W' a,
    multiply_congr (.eqRefl _) (tests.allOpen.wk.impE ha), RationalDivision.multiply_zero_right _]

/-- A caller may supply its own summand body and parameter for the correlations. -/
theorem vanishing (f g : PTm 2) (N W V x y : PTm n)
    (tests : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      applyRow f (Syn.shift N) (Syn.shift V) (var 0) (Syn.shift x) ≐ scalarZero))
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ multiply (inst2 f (var 0) (Syn.shift x))
        (correlation (Syn.shift N) (Syn.shift W) (Syn.shift V) (var 0)))) :
    Γ ⊢[PRAAx] sum g N y ≐ scalarZero := by
  refine (RationalKernel.sum_eq _ _ _ _ _ ?_).eqTrans (weighted_zero f N W V x tests)
  ipra_bind u hu shifting [N,W,V,x] using [subst_payload]
  exact (terms.allOpen.wk.impE hu).eqTrans (body_at f entries N' W' V' x' u).eqSymm

#print axioms grid_at
#print axioms applyRow_at
#print axioms entries_at
#print axioms correlation_at
#print axioms body_at
#print axioms exchange
#print axioms weighted_zero
#print axioms vanishing

end LeanProofs.IPRA.AnalyticNumberTheory.RationalResidueCorrelation
