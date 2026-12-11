import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.SignedGridProduct
import IPRADerivations.Foundations.GapDecision

/-!
# Finite signed Gram expansion

The energy of the signed row sums is the complete sum of the column Gram
entries. Flatten the pair of column indices before exchanging the sums.
The result applies to arbitrary bounded bodies and symbolic row and column
counts, including the weighted character rows in the twist estimate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteGramEnergy

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev inputRow (f : ZB3) : ZB := ⟨rowB f.pos, rowB f.neg⟩

private abbrev pairParam (L u x : PTm n) := pairT L (pairT (pairT u x) (pairT u x))

private abbrev pairProduct (f : ZB3) := SignedGridProduct.body (inputRow f) (inputRow f)

/-- At a row and a flattened pair of columns, the signed product of the two entries. -/
def gram (f : ZB3) : ZB3 :=
  ⟨inst2 (pairProduct f).pos (var 1) (pairParam (fstT (var 2)) (var 0) (sndT (var 2))),
    inst2 (pairProduct f).neg (var 1) (pairParam (fstT (var 2)) (var 0) (sndT (var 2)))⟩

/-- A signed matrix entry at a literal row and column. -/
def entry (f : ZB3) (u j x : PTm n) : ZT n := ⟨inst3 f.pos u j x, inst3 f.neg u j x⟩

private theorem gram_at (f : ZB3) (u j L x : PTm n) :
    Γ ⊢[PRAAx] (inst3 (gram f).pos u j (pairT L x) ≐ inst2 (pairProduct f).pos j (pairParam L u x)) ⋏
      (inst3 (gram f).neg u j (pairT L x) ≐ inst2 (pairProduct f).neg j (pairParam L u x)) := by
  have data : Γ ⊢[PRAAx] pairParam (fstT (pairT L x)) u (sndT (pairT L x)) ≐ pairParam L u x :=
    congrPairT (fst_pair _ _) (congrPairT (congrPairT (.eqRefl _) (snd_pair _ _))
      (congrPairT (.eqRefl _) (snd_pair _ _)))
  simp only [gram, inst3, pairParam, subst_inst2, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact .andI (congrInst2 (pairProduct f).pos (.eqRefl j) data)
    (congrInst2 (pairProduct f).neg (.eqRefl j) data)

/-- The Gram summand is the product of the two entries read from the same row. -/
theorem gram_product_at (f : ZB3) (u i L x : PTm n) :
    let value := entry f u (rem i L) x * entry f u (quo i L) x
    Γ ⊢[PRAAx] (inst3 (gram f).pos u i (pairT L x) ≐ value.pos) ⋏
      (inst3 (gram f).neg u i (pairT L x) ≐ value.neg) := by
  intro value
  have encoded := gram_at (Γ := Γ) f u i L x
  have product := SignedGridProduct.body_at (Γ := Γ) (inputRow f) (inputRow f) i L (pairT u x) (pairT u x)
  have base (body : PTm 3) (j : PTm n) :
      Γ ⊢[PRAAx] inst2 (rowB body) j (pairT u x) ≐ inst3 body u j x := by
    rw [inst2_rowB]
    exact congrInst3 body (fst_pair _ _) (.eqRefl _) (snd_pair _ _)
  exact .andI (encoded.andE₁.eqTrans (product.andE₁.eqTrans
      (congrAdd (congrMul (base f.pos _) (base f.pos _)) (congrMul (base f.neg _) (base f.neg _)))))
    (encoded.andE₂.eqTrans (product.andE₂.eqTrans
      (congrAdd (congrMul (base f.pos _) (base f.neg _)) (congrMul (base f.neg _) (base f.pos _)))))

private theorem gram_row (f : ZB3) (u L x : PTm n) (posL : Γ ⊢[PRAAx] L ≐ succ (pred L)) :
    ZT.toZ Γ ((gram f).rows.val u (pairT (L*L) (pairT L x))) =
      ZT.toZ Γ (f.rows.val u (pairT L x)) * ZT.toZ Γ (f.rows.val u (pairT L x)) := by
  let data := pairT u (pairT L x)
  let target := pairParam L u x
  have positive : Γ ⊢[PRAAx] ap2 (sumF (rowB (gram f).pos)) (L*L) data ≐
      ap2 (sumF (pairProduct f).pos) (L*L) target := by
    refine sum_congr_bounded _ _ data target (L*L) ?_
    ipra_enter [_hi] using [data, target, pairParam]
    rw [inst2_rowB]
    exact (congrInst3 (gram f).pos (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      (gram_at f (Syn.shift u) (var 0) (Syn.shift L) (Syn.shift x)).andE₁
  have negative : Γ ⊢[PRAAx] ap2 (sumF (rowB (gram f).neg)) (L*L) data ≐
      ap2 (sumF (pairProduct f).neg) (L*L) target := by
    refine sum_congr_bounded _ _ data target (L*L) ?_
    ipra_enter [_hi] using [data, target, pairParam]
    rw [inst2_rowB]
    exact (congrInst3 (gram f).neg (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      (gram_at f (Syn.shift u) (var 0) (Syn.shift L) (Syn.shift x)).andE₂
  simp only [ZB.toZ_val, ZB3.rows]
  rw [natEq ((oB_at (gram f).pos u (L*L) (pairT L x)).eqTrans positive),
    natEq ((oB_at (gram f).neg u (L*L) (pairT L x)).eqTrans negative),
    natEq (oB_at (Γ := Γ) f.pos u L x), natEq (oB_at (Γ := Γ) f.neg u L x)]
  exact SignedGridProduct.sum_eq (inputRow f) (inputRow f) L L (pairT u x) (pairT u x) posL

private abbrev energyBody (f : ZB3) : PTm 2 :=
  zabs (⟨oB f.pos, oB f.neg⟩ : ZT 2) * zabs (⟨oB f.pos, oB f.neg⟩ : ZT 2)

/-- The natural sum of squared magnitudes of the signed row sums. -/
def energy (f : ZB3) (L m x : PTm n) : PTm n := ap2 (sumF (energyBody f)) m (pairT L x)

private theorem read_energy (f : ZB3) (u x : PTm n) :
    ZT.toZ Γ ((ZB.ofNat (energyBody f)).val u x) =
      ZT.toZ Γ (f.rows.val u x) * ZT.toZ Γ (f.rows.val u x) := by
  have read : inst2 (energyBody f) u x = zabs (f.rows.val u x) * zabs (f.rows.val u x) := by
    simp only [inst2, energyBody, zabs, ad, ZB3.rows, ZB.val, PTm.subst_mul, PTm.subst_add, PTm.subst_monus]
  simp only [ZB.toZ_val, ZB.ofNat, read, show inst2 (zero : PTm 2) u x = zero by simp [inst2],
    Q.mk_zero, map_zero, sub_zero]
  simpa only [ZB.toZ_val] using zabs_sq (Γ := Γ) (f.rows.val u x)

/-- Exchange the row energy for the sum of the column Gram entries. -/
theorem energy_eq_gram (f : ZB3) (L m x : PTm n) (posL : Γ ⊢[PRAAx] L ≐ succ (pred L)) :
    Groth.ι (Q.mk Γ (energy f L m x)) = ZT.toZ Γ ((gram f).cols.sum (L*L) (pairT m (pairT L x))) := by
  unfold energy
  rw [← ZB.toZ_sum_ofNat]
  refine (ZB.toZ_sum_congr (ZB.ofNat (energyBody f)) (gram f).rows (pairT L x)
    (pairT (L*L) (pairT L x)) m ?_).trans (ZB3.toZ_fubini (gram f) m (L*L) (pairT L x))
  ipra_enter [_hi] with [posL]
  exact ZT.derive ((read_energy f (var 0) (pairT (Syn.shift L) (Syn.shift x))).trans
    (gram_row f (var 0) (Syn.shift L) (Syn.shift x) posL).symm)

#print axioms energy_eq_gram
#print axioms gram_product_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteGramEnergy
