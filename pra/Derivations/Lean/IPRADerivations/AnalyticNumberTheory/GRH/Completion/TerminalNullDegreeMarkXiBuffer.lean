import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkXiPower

/-! An explicit Gaussian-rational table of weighted coupling powers. -/

set_option autoImplicit false
set_option maxHeartbeats 188000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (embed_congr embedBody embed_sum)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum sum_multiply multiply_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gaussianXiBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT x
  gaussianXiTerm (fstT (fstT x)) (sndT (fstT x)) (fstT y) (fstT (sndT y)) (sndT (sndT y))
    (var 0) (sndT (var 1))

def gaussianXiRow : PTm 2 :=
  GaussianRationalFiniteSum.sum gaussianXiBody (fstT (var 1)) (pairT (sndT (var 1)) (var 0))

def gaussianXi (p N T J B m : PTm n) :=
  sequence gaussianXiRow (succ N) (pairT m (xiData p N T J B))
ipra_subst gaussianXi

theorem gaussian_xi_body_at (p N T J B i k : PTm n) :
    Γ ⊢[PRAAx] inst2 gaussianXiBody i (pairT (xiData p N T J B) k) ≐ gaussianXiTerm p N T J B i k := by
  simp only [gaussianXiBody,inst2,subst_gaussianXiTerm,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  let x := xiData p N T J B
  have l := (congrFst (fst_pair (Γ := Γ) x k)).eqTrans (fst_pair (pairT p N) (pairT T (pairT J B)))
  have r := (congrSnd (fst_pair (Γ := Γ) x k)).eqTrans (snd_pair (pairT p N) (pairT T (pairT J B)))
  have t := (congrSnd r).eqTrans (snd_pair T (pairT J B))
  ipra_rw [l.fstE,l.sndE,r.fstE,t.fstE,t.sndE,snd_pair x k] using [subst_gaussianXiTerm]

theorem gaussian_xi_at (p N T J B m k : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ N)) :
    Γ ⊢[PRAAx] entry (gaussianXi p N T J B m) k ≐
      GaussianRationalFiniteSum.sum gaussianXiBody m (pairT (xiData p N T J B) k) := by
  refine (sequence_decode gaussianXiRow hk).eqTrans ?_
  ipra_eval [gaussianXiRow,GaussianRationalFiniteSum.subst_sum]


#print axioms gaussian_xi_body_at
#print axioms gaussian_xi_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
