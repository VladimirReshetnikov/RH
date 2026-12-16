import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorSize
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadGaussianScale

/-! Encode a square Gaussian-rational table as two signed integer
programs. The common denominator depends on the table and its order
alone, independently of the width of the translated block. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorCode

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (represents represents_congr subst_represents)
open GaussianRootAlgebra (equal_of_values equal_refl)
open ComplexLogarithmRemainder (re im code subst_code eval_re_code eval_im_code)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence entry)
open LeanProofs.IPRA.Analysis.SpreadGaussianScale (numerator denominator subst_numerator subst_denominator positive value)
open SpreadProjectorGram (Projector parameter subst_parameter size)
open SpreadProjectorTrace (entryAt subst_entryAt)
open SpreadProjectorSize (clears onto exact_size)
open GaussianRationalRowElimination (shape)
open GaussianRationalRankNullityCriterion (rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def row : PTm 2 := entryAt (fstT (var 1)) (sndT (var 1)) (var 0)

def flat (E L : PTm n) := sequence row (L*L) (pairT E L)

def cost (E L : PTm n) := denominator (L*L) (flat E L)

ipra_subst flat
ipra_subst cost

theorem flat_at (E L j : PTm n) (hj : Γ ⊢[PRAAx] lt j (L*L)) :
    Γ ⊢[PRAAx] entry (flat E L) j ≐ entryAt E L j := by
  refine (sequence_decode row hj).eqTrans ?_
  ipra_eval [row,subst_entryAt]

theorem funded (E L : PTm n) : Γ ⊢[PRAAx] le one (cost E L) := positive _ _

private def sample (B : PTm 2) (j y : PTm n) :=
  let L := fstT (sndT y)
  let x := sndT (sndT y)
  numerator (L*L) (flat (inst2 B L x) L) j

ipra_subst sample

def program (B : PTm 2) : Projector :=
  let q := sample B (var 0) (var 1)
  ⟨⟨(re q).pos,(re q).neg⟩,⟨(im q).pos,(im q).neg⟩⟩

private theorem fields (B : PTm 2) (j y : PTm n) :
    (program B).re.val j y = re (sample B j y) ∧
    (program B).im.val j y = im (sample B j y) := by
  change ZT.subst ![j,y] (re (sample B (var 0) (var 1))) = _ ∧
    ZT.subst ![j,y] (im (sample B (var 0) (var 1))) = _
  simp [re,im,ZT.subst]

theorem read (B : PTm 2) (E L N x j : PTm n) (e : Γ ⊢[PRAAx] inst2 B L x ≐ E)
    (hj : Γ ⊢[PRAAx] lt j (L*L)) :
    let y := parameter L N x
    Γ ⊢[PRAAx] represents (entryAt E L j)
      (code ((program B).re.val j y) ((program B).im.val j y)) (cost E L) := by
  intro y
  rw [(fields B j y).1,(fields B j y).2]
  refine represents_congr (flat_at E L j hj) ?_ (.eqRefl _) (value _ _ _ hj)
  have h : Γ ⊢[PRAAx] sample B j y ≐ numerator (L*L) (flat E L) j := by
    dsimp only [sample,y,parameter]
    ipra_rw [snd_pair N (pairT L x),fst_pair L x,snd_pair L x,e] using [subst_numerator,subst_flat]
  ipra_rw [h] using [GaussianRootAlgebra.subst_equal,subst_code]
  apply equal_of_values <;> simp only [eval_re_code,eval_im_code]

theorem cleared (B : PTm 2) (E L N x : PTm n) (e : Γ ⊢[PRAAx] inst2 B L x ≐ E) :
    Γ ⊢[PRAAx] clears (program B) E L N x (cost E L) := by
  unfold clears
  ipra_enter [hj] with [e] using [subst_cost]
  exact read B _ _ (Syn.shift N) _ _ e hj

theorem size_at (B : PTm 2) (A L M N x : PTm n) (e : Γ ⊢[PRAAx] inst2 B L x ≐ onto A L M)
    (hA : Γ ⊢[PRAAx] shape A L M) (hL : Γ ⊢[PRAAx] le one L) :
    let D := cost (onto A L M) L
    Γ ⊢[PRAAx] size (program B) L N x ≐ D*D*rank A L M :=
  exact_size _ _ _ _ _ _ _ hA hL (funded _ _) (cleared B _ _ N _ e)

#print axioms size_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorCode
