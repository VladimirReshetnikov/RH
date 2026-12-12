import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassTrace

/-! The averaging operator uses a parameter for the left member
of a pairing. Repack the conjugation data to pair the mean against
the original character or against itself. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (boundedRange inverseLaw contract)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassPairing (average average_at orbit_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def repack (p : PTm 2) : PTm 2 :=
  let z := var 1
  inst2 p (var 0) (pairT (fstT z) (sndT (fstT (sndT z))))

def args (G x y : PTm n) := pairT G (pairT x y)

ipra_subst args

theorem repack_at (p : PTm 2) (g i G x y a : PTm n) :
    Γ ⊢[PRAAx] inst2 (repack p) i (pairT g (pairT (args G x y) a)) ≐
      inst2 p i (pairT g (pairT x y)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT g (pairT (args G x y) a)] (repack p) ≐ _
  simp only [repack,args,subst_inst2,subst_pairT,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst2]

private theorem bounded (p : PTm 2) (N g G x y a : PTm n)
    (h : Γ ⊢[PRAAx] boundedRange p N (pairT g (pairT x y))) :
    Γ ⊢[PRAAx] boundedRange (repack p) N (pairT g (pairT (args G x y) a)) := by
  unfold boundedRange
  ipra_enter [hi] using [subst_args]
  have e := h.allOpen.wk.impE hi
  simp only [Syn.shift,subst_pairT] at e
  exact lt_congr (repack_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) e

private theorem inverse (p q : PTm 2) (N g G x y a : PTm n)
    (h : Γ ⊢[PRAAx] inverseLaw p q N (pairT g (pairT x y))) :
    Γ ⊢[PRAAx] inverseLaw (repack p) (repack q) N (pairT g (pairT (args G x y) a)) := by
  unfold inverseLaw
  ipra_enter [hi] using [subst_args]
  have e := h.allOpen.wk.impE hi
  simp only [Syn.shift,subst_pairT] at e
  exact (repack_at _ _ _ _ _ _ _).eqTrans
    ((congrInst2 q (repack_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans e)

theorem permutation (p q : PTm 2) (N g G x y a : PTm n)
    (h : Γ ⊢[PRAAx] contract p q N (pairT g (pairT x y))) :
    Γ ⊢[PRAAx] contract (repack p) (repack q) N (pairT g (pairT (args G x y) a)) := by
  unfold contract at h
  ipra_rcases h as ⟨hp,hq,hl,hr⟩
  exact .andI (bounded _ _ _ _ _ _ _ hp) (.andI (bounded _ _ _ _ _ _ _ hq)
    (.andI (inverse _ _ _ _ _ _ _ _ hl) (inverse _ _ _ _ _ _ _ _ hr)))

theorem mean_at (Y p : PTm 2) (i G x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (average Y (repack p)) i (args G (args G x y) y) ≐
      inst2 (average Y p) i (args G x y) := by
  refine (average_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) ?_).eqTrans (average_at _ _ _ _ _).eqSymm)
  ipra_qsum_congr [hg] using [subst_args]
  exact (orbit_at _ _ _ _ _ _).eqTrans
    ((congrInst2 Y (repack_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (orbit_at _ _ _ _ _ _).eqSymm)

#print axioms permutation
#print axioms mean_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
