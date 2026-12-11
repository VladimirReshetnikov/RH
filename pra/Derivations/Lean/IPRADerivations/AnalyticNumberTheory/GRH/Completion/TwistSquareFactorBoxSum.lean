import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! A product majorant on the factor box sums as the product of its
one-dimensional sums, at the literal mixed-radix quotient and remainder. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareFactorBoxSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productData (B x y : PTm n) : PTm n := pairT B (pairT x y)

def productBody (f g : PTm 2) : PTm 2 :=
  let B := fstT (var 1)
  let x := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  qmul (inst2 f (quo (var 0) B) x) (inst2 g (rem (var 0) B) y)

ipra_subst productData

private theorem singleton_vec (x : PTm n) : (fun _ : Fin 1 => x) = ![x] := by
  funext j
  fin_cases j
  rfl

theorem product_at (f g : PTm 2) (B x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (productBody f g) i (productData B x y) ≐
      qmul (inst2 f (quo i B) x) (inst2 g (rem i B) y) := by
  let z := productData B x y
  have hB : Γ ⊢[PRAAx] fstT z ≐ B := fst_pair B (pairT x y)
  have both := snd_pair (Γ := Γ) B (pairT x y)
  change Γ ⊢[PRAAx] Syn.subst ![i, z] (productBody f g) ≐ _
  simp only [productBody, subst_inst2, GaussianRationalHorner.subst_qmul, subst_ap2, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr (congrInst2 f (congrAp2 quoF (.eqRefl i) hB) both.fstE)
    (congrInst2 g (congrAp2 remF (.eqRefl i) hB) both.sndE)

private theorem product_block (f g : PTm 2) (B x y i : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] inst2 (blockBody (productBody f g)) i (pairT B (productData B x y)) ≐
      qmul (inst2 f i x) (sum g B y) := by
  refine (block_body_at (productBody f g) B i (productData B x y)).eqTrans ?_
  ipra_qsum_congr [hj] with [hB] using [subst_productData, subst_inst2]
  have qr := BlockSum.qr_block (i := Syn.shift i) (Common.pos_of_one_le hB) hj
  ipra_rw [product_at, mul_comm (Syn.shift B) (Syn.shift i), qr.andE₁, qr.andE₂]

/-- Sum the literal product of two weights over a mixed-radix rectangle. -/
theorem sum_product_box (f g : PTm 2) (K B x y : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] sum (productBody f g) (K*B) (productData B x y) ≐ qmul (sum f K x) (sum g B y) := by
  have reshape := (sum_index_congr (productBody f g) (mul_comm K B) (.eqRefl _)).eqTrans
    (sum_blocks (Γ := Γ) (productBody f g) B K (productData B x y))
  refine reshape.eqTrans ?_
  ipra_qsum_congr [hi] with [hB] using
    [GaussianRationalBlockSums.blockTotal, subst_productData, GaussianRationalFiniteSum.subst_sum]
  exact product_block f g (Syn.shift B) (Syn.shift x) (Syn.shift y) (var 0) hB

/-- One scale row and three copies of a factor weight sum to the
scale sum times the cube of the factor sum. -/
theorem scale_triple_sum (scaleWeight f : PTm 2) (B s x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    let last := productBody (productBody (productBody scaleWeight f) f) f
    let args := productData B (productData B (productData B s x) x) x
    let F := sum f B x
    Γ ⊢[PRAAx] sum last (((two*B)*B)*B) args ≐
      qmul (qmul (qmul (sum scaleWeight two s) F) F) F := by
  intro last args F
  have first := sum_product_box scaleWeight f two B s x hB
  have second := sum_product_box (productBody scaleWeight f) f (two*B) B (productData B s x) x hB
  have third := sum_product_box (productBody (productBody scaleWeight f) f) f
    ((two*B)*B) B (productData B (productData B s x) x) x hB
  ipra_rw [third, second, first]

#print axioms scale_triple_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareFactorBoxSum
