import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairSearch

/-! Store a conjugate address for every scalar at one label.
The table uses only the pool, degree, label and tolerance. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalConjugation (point subst_point)
open GaussianRationalMetric (qsub qnormSq squaredTolerance bounded distanceBounded
  subst_qsub subst_qnormSq subst_squaredTolerance)
open RationalArgmin (left subst_left)
open TerminalGeneratorProjection (subst_target approx)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def companionBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  companion (fstT x) (sndT x) (fstT y) (fstT (sndT y)) (sndT (sndT y)) (var 0)

def companions (W m i E R : PTm n) :=
  sequence companionBody (succ (fstT W)) (searchData W m i E R)

ipra_subst companions [subst_searchData]

variable (W m i E R j : PTm n)

theorem companion_at (hj : Γ ⊢[PRAAx] lt j (succ (fstT W))) :
    Γ ⊢[PRAAx] get (redirect W (companions W m i E R)) j ≐ companion W m i E R j := by
  let D := companions W m i E R
  have e : Γ ⊢[PRAAx] get (redirect W D) j ≐ entry D j := by
    unfold get redirect
    ipra_rw [fst_pair (fstT W) D,snd_pair (fstT W) D]
    exact entry_congr (.eqRefl _) (Division.div_mod_of_lt (.eqRefl _) hj).andE₂
  refine e.eqTrans ((sequence_decode companionBody (x := searchData W m i E R) hj).eqTrans ?_)
  simp only [inst2,companionBody,searchData,subst_companion,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair (pairT W m) (pairT i (pairT E R)),snd_pair (pairT W m) (pairT i (pairT E R)),
    fst_pair W m,snd_pair W m,fst_pair i (pairT E R),snd_pair i (pairT E R),fst_pair E R,snd_pair E R]
    using [subst_companion]

theorem paired_of_companion (B k : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (succ (fstT W))) (hk : Γ ⊢[PRAAx] lt k (succ (fstT W)))
    (h : Γ ⊢[PRAAx] approx (point (evaluation W m i k)) (evaluation W m i j) E B R) :
    Γ ⊢[PRAAx] pairedSample W (companions W m i E R) m i E B R j :=
  TerminalGeneratorProjection.transport
    (GaussianRationalConjugation.point_congr (target_congr _ _ (get_congr W (companion_at W m i E R j hj))))
    (.eqRefl _) (companion_works W m i E R j B k hk h)

#print axioms companion_at
#print axioms paired_of_companion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
