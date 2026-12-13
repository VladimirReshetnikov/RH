import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkXiSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkTransformPower

/-! Each term of the coupling sum may be weighted before taking its
p-power, even if the selected coefficient lies outside the padded power. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalGaussianEmbedding (embed subst_embed embed_zero embed_multiply)
open RationalGaussianRealPart (embed_congr)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPolynomialPowers (subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedFamily (A T N m d U w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ weightedEntries (entry (Syn.shift A) (var 0))
    (entry (Syn.shift T) (var 0)) (Syn.shift N) (Syn.shift d) (Syn.shift U) (Syn.shift w))
ipra_subst weightedFamily [Syn.shift_subst,Syn.subst_shift,subst_entry,subst_weightedEntries]

theorem weighted_family_at (A T N m d U w i : PTm n)
    (h : Γ ⊢[PRAAx] weightedFamily A T N m d U w) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] weightedEntries (entry A i) (entry T i) N d U w := by
  ipra_elim h at i with [hi] using [weightedFamily,subst_entry,subst_weightedEntries]

theorem weighted_padded (A T N d U w k : PTm n) (ha : Γ ⊢[PRAAx] weightedEntries A T N d U w)
    (hk : Γ ⊢[PRAAx] lt k (cutoff d U)) :
    Γ ⊢[PRAAx] qmul (weight d U w k) (embed (RationalPolynomialBuffersGaussianEmbedding.padded A (succ N) k)) ≐
      GaussianRationalLinearProduct.padded T (succ N) k := by
  ipra_cases (lt_or_le k (succ N)) as [ok,big] with [ha,hk]
  · refine (qmul_congr (.eqRefl _) (embed_congr (padded_inside _ _ _ ok))).eqTrans ?_
    exact (weighted_entry _ _ _ _ _ _ _ ha ok hk).eqTrans
      (GaussianRationalLinearProduct.padded_inside _ _ _ ok).eqSymm
  · refine (qmul_congr (.eqRefl _) ((embed_congr (padded_outside _ _ _ big)).eqTrans
      embed_zero)).eqTrans ?_
    exact (qmul_zero_right _).eqTrans (GaussianRationalLinearProduct.padded_outside _ _ _ big).eqSymm

def gaussianXiTerm (p N T J B i k : PTm n) :=
  let b := pw p (entry J i)
  qmul (embed (entry B i)) (GaussianRationalLinearProduct.padded
    (GaussianRationalPolynomialPowers.power (entry T i) N b) (succ (b*N)) k)
ipra_subst gaussianXiTerm [GaussianRationalLinearProduct.subst_padded,pw,subst_ap2,
  subst_power,subst_qmul,subst_embed,subst_entry]

theorem weighted_xi_term (p N A T J B i k d U w : PTm n)
    (ha : Γ ⊢[PRAAx] rationalSupport (entry A i) N d U)
    (ht : Γ ⊢[PRAAx] weightedEntries (entry A i) (entry T i) N d U w)
    (hk : Γ ⊢[PRAAx] lt k (cutoff d U)) :
    Γ ⊢[PRAAx] qmul (weight d U w k) (embed (xiTerm p N A J B i k)) ≐
      gaussianXiTerm p N T J B i k := by
  let b := pw p (entry J i)
  let y := RationalPolynomialBuffersGaussianEmbedding.padded
    (RationalPolynomialPowers.power (entry A i) N b) (succ (b*N)) k
  let x := weight d U w k
  let c := entry B i
  have eq := weighted_padded _ _ _ d U w k
    (transform_power _ _ _ _ _ _ b ha ht) hk
  exact (qmul_congr (.eqRefl x) (embed_multiply c y)).eqTrans
    ((qmul_associative x (embed c) (embed y)).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative x (embed c)) (.eqRefl (embed y))).eqTrans
        ((qmul_associative (embed c) x (embed y)).eqTrans (qmul_congr (.eqRefl (embed c)) eq))))

#print axioms weighted_family_at
#print axioms weighted_padded
#print axioms weighted_xi_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
