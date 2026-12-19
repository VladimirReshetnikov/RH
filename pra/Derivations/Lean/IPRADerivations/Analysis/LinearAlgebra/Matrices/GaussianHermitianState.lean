import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianHermitianNewton

/-! Both Hermitian lifts store a fixed pair `(A, N)` alongside a changing
triple `(F, E, c)`. The initial state and the projection rules do not depend
on which matrix correction is used in the successor step. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedHermitianLift

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalConjugation (point point_mul point_congr point_canonical)
open GaussianRationalHorner (qmul canonical_congr)
open GaussianRationalPowerAlgebra (power_one power_add)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedMatrixAlgebra (matAdd matScale matAdd_congr matScale_congr sameBit
  sameBit_of_same same_refl)
open SpreadMatrixTrace (same row chain star)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def param (A F E c N : PTm n) : PTm n := pairT (pairT A N) (pairT F (pairT E c))
def pA (p : PTm n) : PTm n := fstT (fstT p)
def pN (p : PTm n) : PTm n := sndT (fstT p)
def sF (st : PTm n) : PTm n := fstT st
def sE (st : PTm n) : PTm n := fstT (sndT st)
def sC (st : PTm n) : PTm n := sndT (sndT st)

ipra_subst param
ipra_subst pA
ipra_subst pN
ipra_subst sF
ipra_subst sE
ipra_subst sC

def stateBase : PTm 1 := sndT (var 0)

theorem pA_param (A F E c N : PTm n) : Γ ⊢[PRAAx] pA (param A F E c N) ≐ A :=
  (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)

theorem pN_param (A F E c N : PTm n) : Γ ⊢[PRAAx] pN (param A F E c N) ≐ N :=
  (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)

theorem state_zero (step : PTm 3) (A F E c N : PTm n) :
    Γ ⊢[PRAAx] ap2 (rec2 stateBase step) zero (param A F E c N) ≐ pairT F (pairT E c) := by
  refine (rec2_zero stateBase step (param A F E c N)).eqTrans ?_
  simp only [stateBase, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  exact snd_pair (pairT A N) (pairT F (pairT E c))

section Projections

variable {s F E c : PTm n}

theorem read_F (h : Γ ⊢[PRAAx] s ≐ pairT F (pairT E c)) :
    Γ ⊢[PRAAx] sF s ≐ F :=
  (congrFst h).eqTrans (fst_pair _ _)

private theorem read_Ec (h : Γ ⊢[PRAAx] s ≐ pairT F (pairT E c)) :
    Γ ⊢[PRAAx] sndT s ≐ pairT E c :=
  (congrSnd h).eqTrans (snd_pair _ _)

theorem read_E (h : Γ ⊢[PRAAx] s ≐ pairT F (pairT E c)) :
    Γ ⊢[PRAAx] sE s ≐ E :=
  (congrFst (read_Ec h)).eqTrans (fst_pair _ _)

theorem read_C (h : Γ ⊢[PRAAx] s ≐ pairT F (pairT E c)) :
    Γ ⊢[PRAAx] sC s ≐ c :=
  (congrSnd (read_Ec h)).eqTrans (snd_pair _ _)

end Projections

theorem same_of_eq {T T' M N : PTm n} (h : Γ ⊢[PRAAx] T ≐ T') :
    Γ ⊢[PRAAx] same T T' M N := by
  unfold same row
  ipra_enter [hi,hj] with [h]
  exact cell_congr h (.eqRefl _) (.eqRefl _)

/-! ## Invariant components shared by both recurrences

The coefficient of the defect is `c` or `4 δ c` depending on the lift.
Transport either coefficient as a whole, separately from the squaring law for `c`. -/

theorem pullback_bit {G' G F' F E' E d' d N : PTm n}
    (hf : Γ ⊢[PRAAx] F' ≐ F) (he : Γ ⊢[PRAAx] E' ≐ E) (hd : Γ ⊢[PRAAx] d' ≐ d)
    (h : Γ ⊢[PRAAx] same (pull G' F N) (matAdd G (matScale d E N N) N N) N N) :
    Γ ⊢[PRAAx] sameBit (pull G' F' N) (matAdd G (matScale d' E' N N) N N) N N ≐ one :=
  sameBit_of_same (chain (pull_congr (same_refl G' N N) (same_of_eq hf))
    (chain h (matAdd_congr (same_refl G N N) (matScale_congr hd.eqSymm (same_of_eq he.eqSymm)))))

theorem adjoint_bit {E' E N : PTm n} (he : Γ ⊢[PRAAx] E' ≐ E)
    (h : Γ ⊢[PRAAx] same (adjoint E N N) E N N) :
    Γ ⊢[PRAAx] sameBit (adjoint E' N N) E' N N ≐ one :=
  sameBit_of_same (chain (star (same_of_eq he)) (chain h (same_of_eq he.eqSymm)))

theorem scalar_zero {x c : PTm n} (hx : Γ ⊢[PRAAx] x ≐ c) (hc : Γ ⊢[PRAAx] point c ≐ c) :
    Γ ⊢[PRAAx] point x ≐ x ⋏ x ≐ power c (pw two zero) :=
  .andI ((point_congr hx).eqTrans (hc.eqTrans hx.eqSymm))
    (hx.eqTrans ((power_one c (canonical_congr hc.eqSymm (point_canonical c))).eqSymm.eqTrans
      (congrAp2 powerF (pw_zero two).eqSymm (.eqRefl c))))

theorem scalar_succ {x y c k : PTm n} (hy : Γ ⊢[PRAAx] y ≐ qmul x x)
    (hx : Γ ⊢[PRAAx] point x ≐ x) (hpow : Γ ⊢[PRAAx] x ≐ power c (pw two k)) :
    Γ ⊢[PRAAx] point y ≐ y ⋏ y ≐ power c (pw two (succ k)) := by
  have hpw : Γ ⊢[PRAAx] pw two (succ k) ≐ pw two k + pw two k :=
    (pw_succ two k).eqTrans (by simp only [two]; ipra_ring)
  exact .andI ((point_congr hy).eqTrans
    (((point_mul x x).eqTrans (qmul_congr hx hx)).eqTrans hy.eqSymm))
    ((hy.eqTrans (qmul_congr hpow hpow)).eqTrans
      ((power_add c (pw two k) (pw two k)).eqSymm.eqTrans (congrAp2 powerF hpw.eqSymm (.eqRefl c))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedHermitianLift
