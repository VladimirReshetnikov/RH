import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairFilter

/-! # Computing the four indices of a retained pair

The output and the two term indices come from a filtered triple.
The second term supplies the piece, including for mixed pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan

open_ipra
open LeanProofs.IPRA.Foundations
open RationalMetricTraceInequalities (hsInner subst_hsInner)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open PairData (keep subst_keep required subst_required)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open FilteredTriples (data count out row col subst_data subst_count)
variable {mixed : Bool} {tag X g K : PTm 2} {p : PairData}
variable {H s B M z y v x i k m w : PTm n}

def piece (K tag : PTm 2) : PTm 2 :=
  let a := sndT (sndT (var 1))
  let z := fstT (fstT (sndT a))
  inst2 tag (col K) (pairT (out K) z)

def attach (p : PairData) (K tag : PTm 2) : PairData :=
  {p with out := out K, piece := piece K tag, left := row K, right := col K}

theorem piece_at (K tag : PTm 2) (w M B H s z y v x : PTm n) :
    let u := data M B (payload H s z y v x)
    Γ ⊢[PRAAx] inst2 (piece K tag) w u ≐ inst2 tag (inst2 (col K) w u) (pairT (inst2 (out K) w u) z) := by
  intro u
  unfold u inst2
  simp only [piece,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  refine congrInst2 tag (.eqRefl _) (Common.congrPairT (.eqRefl _) ?_)
  unfold data payload
  ipra_rw [snd_pair _ _,snd_pair _ _,snd_pair _ _,fst_pair _ _,fst_pair _ _]

theorem location (p : PairData) (hi : Γ ⊢[PRAAx] lt i M) (hk : Γ ⊢[PRAAx] lt k B)
    (hm : Γ ⊢[PRAAx] lt m B) (x : PTm n)
    (h : Γ ⊢[PRAAx] neg (test mixed tag X g i k m H s z y v ≐ zero)) :
    let a := payload H s z y v x
    let F := filter mixed tag X g
    Γ ⊢[PRAAx] (attach p F tag).located (count F M B a) (data M B a) i (inst2 tag m (pairT i z)) k m := by
  intro a F
  have e := filter_pack mixed tag X g i H s z y v x hk hm
  have hit := FilteredTriples.locate hi hk hm (.impI (h.wk.impE (e.wk.eqSymm.eqTrans Prf.hyp0)))
  let r := FilteredEnumeration.rank F (TripleIndex.pack B i k m) (pairT B a)
  unfold PairData.located
  refine .exI r ?_
  simp only [Fm.subst,subst_lt,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  dsimp only at hit
  ipra_rcases hit as ⟨hr,ho,hl,hm'⟩
  refine .andI hr (.andI ho (.andI ?_ (.andI hl hm')))
  exact (piece_at F tag r M B H s z y v x).eqTrans (congrInst2 tag hm' (Common.congrPairT ho (.eqRefl _)))

#print axioms location

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
