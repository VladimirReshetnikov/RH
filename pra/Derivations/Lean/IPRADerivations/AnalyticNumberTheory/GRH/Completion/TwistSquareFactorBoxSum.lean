import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.BinderTactics

/-! A product majorant on the factor box sums as the product of its
one-dimensional sums, at the literal mixed-radix quotient and remainder. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareFactorBoxSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply sum_index_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)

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
  let payload := productData B x y
  have hB : Γ ⊢[PRAAx] fstT payload ≐ B := fst_pair B (pairT x y)
  have both := snd_pair (Γ := Γ) B (pairT x y)
  have hx := (congrFst both).eqTrans (fst_pair x y)
  have hy := (congrSnd both).eqTrans (snd_pair x y)
  let template : PTm 4 := qmul
    (inst2 f (quo (var 0) (var 1)) (var 2)) (inst2 g (rem (var 0) (var 1)) (var 3))
  have edit : Γ ⊢[PRAAx]
      Syn.subst ![i, fstT payload, fstT (sndT payload), sndT (sndT payload)] template ≐
        Syn.subst ![i, B, x, y] template :=
    Prf.eqCongr template (fun k => by
      fin_cases k <;> first | exact hB | exact hx | exact hy | exact .eqRefl _)
  simpa [inst2, productBody, template, Syn.subst_subst, subst_vecCons, subst_vecEmpty, singleton_vec] using edit

private theorem product_block (f g : PTm 2) (B x y i : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] inst2 (blockBody (productBody f g)) i (pairT B (productData B x y)) ≐
      qmul (inst2 f i x) (sum g B y) := by
  have block := block_body_at (Γ := Γ) (productBody f g) B i (productData B x y)
  refine block.eqTrans ((GaussianRationalFiniteSum.sum_congr_bounded (offB (productBody f g))
    (multiplyBody g) _ _ _ ?_).eqTrans (sum_multiply g (inst2 f i x) B y))
  ipra_enter [hj] with [hB] using [subst_productData, subst_inst2]
  let s (w : PTm n) := Syn.shift w
  let j : PTm (n+1) := var 0
  let b := s B
  let r := s i
  let u := s x
  let v := s y
  let Δ := lt j b :: Γ.map Fm.shift
  have left := inst2_offB_pair (Γ := Δ) (productBody f g) j (b*r) (productData b u v)
  have actual := product_at (Γ := Δ) f g b u v (b*r+j)
  have qr := BlockSum.qr_block (i := r) (Common.pos_of_one_le hB) hj
  have q := (congrAp2 quoF (congrAdd (mul_comm b r) (.eqRefl j)) (.eqRefl b)).eqTrans qr.andE₁
  have rem := (congrAp2 remF (congrAdd (mul_comm b r) (.eqRefl j)) (.eqRefl b)).eqTrans qr.andE₂
  have weights := qmul_congr (congrInst2 f q (.eqRefl u)) (congrInst2 g rem (.eqRefl v))
  exact left.eqTrans (actual.eqTrans (weights.eqTrans (multiply_body_at g (inst2 f r u) j v).eqSymm))

/-- Sum the literal product of two weights over a mixed-radix rectangle. -/
theorem sum_product_box (f g : PTm 2) (K B x y : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] sum (productBody f g) (K*B) (productData B x y) ≐ qmul (sum f K x) (sum g B y) := by
  let payload := productData B x y
  let b := blockBody (productBody f g)
  let G := sum g B y
  have reshape := (sum_index_congr (productBody f g) (mul_comm K B) (.eqRefl payload)).eqTrans
    (sum_blocks (Γ := Γ) (productBody f g) B K payload)
  refine reshape.eqTrans ((GaussianRationalFiniteSum.sum_congr_bounded b (multiplyBody f)
    _ _ _ ?_).eqTrans ((sum_multiply f G K x).eqTrans (qmul_commutative G (sum f K x))))
  ipra_enter [hi] with [hB] using
    [payload, G, subst_productData, GaussianRationalFiniteSum.subst_sum]
  let s (w : PTm n) := Syn.shift w
  let i : PTm (n+1) := var 0
  let Δ := lt i (s K) :: Γ.map Fm.shift
  have cell := product_block f g (s B) (s x) (s y) i hB
  exact cell.eqTrans ((qmul_commutative (Γ := Δ) (inst2 f i (s x)) (sum g (s B) (s y))).eqTrans
    (multiply_body_at f (sum g (s B) (s y)) i (s x)).eqSymm)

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
  exact third.eqTrans (qmul_congr (second.eqTrans (qmul_congr first (.eqRefl F))) (.eqRefl F))

#print axioms scale_triple_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareFactorBoxSum
