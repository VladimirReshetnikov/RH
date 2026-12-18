import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberSum
import IPRADerivations.Combinatorics.FiniteRetraction

/-! # Sum comparison along a finite embedding

Group all terms by their decoded index modulo the smaller length.
Every fiber contains its specified preimage, so nonnegativity
bounds the selected term by the full sum on the fiber. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalFiberSum

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds embeds_at subst_embeds)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open GaussianRationalFubini (rowBody row_entry)
open RationalArgmin (rationalLE rationalLE_congr reflexive subst_rationalLE)
open RationalArithmetic (select_one)
open RationalConvexSecants (nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalNonnegativeFiniteSums (entry_le_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N J i j t x y : PTm n} {F G X Y : PTm 2}

private theorem send_hit (Y : PTm 2) (eq : Γ ⊢[PRAAx] inst2 F i t ≐ j) :
    Γ ⊢[PRAAx] inst2 (rowBody (sendTo F Y)) i (pairT j t) ≐ inst2 Y i t := by
  refine (row_entry _ _ _ _).eqTrans ?_
  rw [send_at]
  exact select_one _ _ _ (eqb_of_eq eq)

theorem entry_le_grouped (hy : Γ ⊢[PRAAx] nonnegativeRows Y N y)
    (hi : Γ ⊢[PRAAx] lt i N) (eq : Γ ⊢[PRAAx] inst2 F i y ≐ j) :
    Γ ⊢[PRAAx] rationalLE (inst2 Y i y) (inst2 (grouped F Y) j (pairT N y)) := by
  refine rationalLE_congr (send_hit Y eq) (grouped_at F Y j N y).eqSymm (entry_le_sum _ _ _ _ hi ?_)
  unfold nonnegativeRows
  ipra_enter [hk] using [subst_pairT,subst_inst2]
  ipra_scope k sh Δ shifting [j,y]
  rw [← GaussianRationalFubini.row_body_at]
  refine .orE (eq_or_ne j' (inst2 F k y')) ?_ ?_
  · exact rationalLE_congr (.eqRefl _) (send_hit (F := F) (i := k) (t := y') (j := j') Y Prf.hyp0.eqSymm).eqSymm (hy.allOpen.wk.wk.impE hk.wk)
  · exact rationalLE_congr (.eqRefl _) ((row_entry _ _ _ _).eqTrans (send_miss (tag := F) (i := k) (x := y') (j := j') Y Prf.hyp0)).eqSymm
      (reflexive _)

private def bucket (G : PTm 2) : PTm 2 :=
  rem (inst2 G (var 0) (fstT (sndT (var 1)))) (fstT (var 1))

private def weight (Y : PTm 2) : PTm 2 := inst2 Y (var 0) (sndT (sndT (var 1)))

private theorem bucket_at (G : PTm 2) (i J t y : PTm n) :
    Γ ⊢[PRAAx] inst2 (bucket G) i (pairT J (pairT t y)) ≐ rem (inst2 G i t) J := by
  ipra_eval [bucket,rem,subst_inst2]
  exact congrAp2 remF (congrInst2 G (.eqRefl i)
    ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))) (.eqRefl _)

private theorem weight_at (Y : PTm 2) (i J t y : PTm n) :
    Γ ⊢[PRAAx] inst2 (weight Y) i (pairT J (pairT t y)) ≐ inst2 Y i y := by
  ipra_eval [weight,subst_inst2]
  exact congrInst2 Y (.eqRefl i) ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))

def reads (X Y F : PTm 2) (J x y t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    (inst2 X (var 0) (Syn.shift x) ≐ inst2 Y (inst2 F (var 0) (Syn.shift t)) (Syn.shift y)))

ipra_subst nonnegativeRows [Syn.subst_shift,Syn.shift_subst,nonnegative,subst_rationalLE,
  GaussianRationalSyntheticBounds.subst_natCode]

ipra_subst reads [Syn.subst_shift,Syn.shift_subst]

theorem sum_of_embedding (pos : Γ ⊢[PRAAx] le one J) (emb : Γ ⊢[PRAAx] embeds F G J N t)
    (hy : Γ ⊢[PRAAx] nonnegativeRows Y N y) (src : Γ ⊢[PRAAx] reads X Y F J x y t) :
    Γ ⊢[PRAAx] rationalLE (sum X J x) (sum Y N y) := by
  let z := pairT J (pairT t y)
  have all : Γ ⊢[PRAAx] covers (bucket G) N J z := by
    unfold covers z
    ipra_enter [_hi] with [pos] using [subst_pairT]
    exact lt_congr (bucket_at G _ _ _ _).eqSymm (.eqRefl _) (div_mod_at (Common.pos_of_one_le pos)).andE₂
  have rows : Γ ⊢[PRAAx] nonnegativeRows (weight Y) N z := by
    unfold nonnegativeRows z
    ipra_enter [hi] using [subst_pairT]
    exact rationalLE_congr (.eqRefl _) (weight_at Y _ _ _ _).eqSymm (hy.allOpen.wk.impE hi)
  have e : Γ ⊢[PRAAx] sum (weight Y) N z ≐ sum Y N y := by
    unfold z
    ipra_qsum_congr [_hi]
    exact RationalDivision.rationalEq_of_eq (weight_at Y _ _ _ _)
  refine rationalLE_congr (.eqRefl _) ((total _ all).eqTrans e) ?_
  unfold z at rows ⊢
  ipra_qsum_congr [hi] with [pos,emb,rows] using [subst_embeds,subst_pairT,
    subst_nonnegativeRows]
  ipra_scope i sh Δ shifting [t,J,y]
  have a := embeds_at emb hi
  have r := div_mod_unique_at (Common.pos_of_one_le pos)
    (show Δ ⊢[PRAAx] i ≐ J'*zero+i by ipra_ring) hi
  have b := (bucket_at (Γ := Δ) G (inst2 F i t') J' t' y').eqTrans
    ((congrAp2 remF a.andE₂ (.eqRefl _)).eqTrans r.andE₂)
  exact rationalLE_congr ((weight_at _ _ _ _ _).eqTrans (src.allOpen.wk.impE hi).eqSymm) (.eqRefl _)
    (entry_le_grouped rows a.andE₁ b)

#print axioms entry_le_grouped
#print axioms sum_of_embedding

end LeanProofs.IPRA.Analysis.RationalFiberSum
