import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkRational

/-! Start ascending order buffers with a scalar at a single marked index.
Adding any two buffers with regular support preserves regularity. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArithmetic (select subst_select select_zero)
open RationalPolynomialBuffersGaussianEmbedding (zeros subst_zeros zeros_lookup added subst_added added_lookup)
open RationalAlgebra (add_congr)
open RationalNormalForm (normalize_well_formed)
open TerminalJetExponential (add_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seedBody : PTm 2 :=
  select (eqb (var 0) (sndT (var 1))) scalarZero (fstT (var 1))

def seed (c j N : PTm n) := sequence seedBody (succ N) (pairT c j)
ipra_subst seed

theorem seed_at (c j N i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] entry (seed c j N) i ≐ select (eqb i j) scalarZero c := by
  refine (sequence_decode seedBody hi).eqTrans ?_
  ipra_eval [seedBody,subst_select,subst_scalarZero]

theorem rational_seed (c j N d U : PTm n) (h : Γ ⊢[PRAAx] regular d U j) :
    Γ ⊢[PRAAx] rationalSupport (seed c j N) N d U := by
  unfold rationalSupport
  ipra_enter [hi,live] with [h] using [subst_entry,subst_scalarZero,subst_regular,subst_seed]
  ipra_scope i sh Δ shifting [c,j,N]
  ipra_cases (eq_or_ne i j') as [eq,ne] with [hi,live,h]
  · ipra_rw [eq] using [subst_regular]
    exact h
  · exact .botE _ (live.impE ((seed_at c' j' N' i hi).eqTrans (select_zero _ _ _ (eqb_of_ne ne))))

theorem rational_zero (N d U : PTm n) : Γ ⊢[PRAAx] rationalSupport (zeros (succ N)) N d U := by
  unfold rationalSupport
  ipra_enter [hi,live] using [subst_entry,subst_scalarZero,subst_regular,subst_zeros]
  exact .botE _ (live.impE (zeros_lookup _ _ hi))

theorem rational_sum (A B N d U : PTm n)
    (ha : Γ ⊢[PRAAx] rationalSupport A N d U) (hb : Γ ⊢[PRAAx] rationalSupport B N d U) :
    Γ ⊢[PRAAx] rationalSupport (added A B (succ N)) N d U := by
  unfold rationalSupport
  ipra_enter [hi,live] with [ha,hb] using
    [subst_rationalSupport,subst_entry,subst_scalarZero,subst_regular,subst_added]
  ipra_scope i sh Δ shifting [A,B,N]
  ipra_cases (eq_or_ne (entry A' i) scalarZero) as [z,nz] with [hi,live,ha,hb]
  · refine rational_at _ _ _ _ _ hb hi (.impI (live.wk.impE ?_))
    exact (added_lookup A' B' _ i hi.wk).eqTrans
      ((add_congr z.wk Prf.hyp0).eqTrans (add_zero_right scalarZero (normalize_well_formed _ _ (le_refl one))))
  · exact rational_at _ _ _ _ _ ha hi nz

#print axioms seed_at
#print axioms rational_seed
#print axioms rational_zero
#print axioms rational_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
