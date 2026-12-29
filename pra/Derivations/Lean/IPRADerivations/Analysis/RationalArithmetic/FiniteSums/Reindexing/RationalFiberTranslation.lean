import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum

/-! # Translating a rational sum over a fibre

If a permutation carries the test at label b to the test at
label a, sum the permuted weights against the original test at b.
No assumptions on the signs or encodings of the weights are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalFiberSum

open_ipra


open GaussianRationalFubini (row_entry row_body_at)
open RationalArithmetic (select subst_select)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPermutationSum (permutes reindexes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t f g : PTm 2} {N a b x z : PTm n}

def transportsTest (t f : PTm 2) (N x z a b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    eqb (inst2 t (inst2 f (var 0) (Syn.shift z)) (Syn.shift x)) (Syn.shift a) ≐
    eqb (inst2 t (var 0) (Syn.shift x)) (Syn.shift b))

ipra_subst transportsTest [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_eqb]

def translatedTerms (t W f : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  let z := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  select (eqb (inst2 t (var 0) x) b) scalarZero (inst2 W (inst2 f (var 0) z) x)

theorem translatedTerms_at (t W f : PTm 2) (x z b i : PTm n) :
    Γ ⊢[PRAAx] inst2 (translatedTerms t W f) i (pairT x (pairT z b)) ≐
      select (eqb (inst2 t i x) b) scalarZero (inst2 W (inst2 f i z) x) := by
  ipra_eval! [translatedTerms,subst_select,subst_scalarZero,subst_inst2,subst_eqb]

theorem translated_sum (W : PTm 2)
    (perm : Γ ⊢[PRAAx] permutes f g N z)
    (h : Γ ⊢[PRAAx] transportsTest t f N x z a b) :
    Γ ⊢[PRAAx] inst2 (grouped t W) a (pairT N x) ≐
      sum (translatedTerms t W f) N (pairT x (pairT z b)) := by
  refine (grouped_at _ _ _ _ _).eqTrans (RationalPermutationSum.sum_eq perm ?_)
  unfold reindexes
  ipra_enter [hi] using [subst_inst2,subst_pairT]
  rw [← row_body_at]
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (translatedTerms_at _ _ _ _ _ _ _).eqSymm)
  rw [send_at]
  ipra_rw [h.allOpen.wk.impE hi] using [subst_select]

#print axioms translatedTerms_at
#print axioms translated_sum

end LeanProofs.IPRA.Analysis.RationalFiberSum
