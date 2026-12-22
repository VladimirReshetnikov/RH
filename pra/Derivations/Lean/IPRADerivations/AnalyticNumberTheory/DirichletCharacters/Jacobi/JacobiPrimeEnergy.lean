import IPRADerivations.Foundations.SingleIndexSums
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiGramColumn
import IPRADerivations.Core.OrderTactics

/-!
# Prime Jacobi energy bound for arbitrary signed inputs

At an odd prime the weighted Gram expansion separates into the diagonal
contribution and the negative square of the input sum. The diagonal
contribution is the prime times the energy of the input. The resulting
bound is an exact primitive-recursive inequality, with the required
constant for composing coprime character transforms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiPrimeEnergy

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open LeanProofs.IPRA.Probability.Variance (ad)
open FiniteGramEnergy (energy energy_eq_gram gram)
open JacobiGramColumn (kernel column_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev squareBody (f : ZB) : PTm 2 := zabs (⟨f.pos, f.neg⟩ : ZT 2) * zabs (⟨f.pos, f.neg⟩ : ZT 2)

/-- The sum of squared magnitudes of the input values before applying the character matrix. -/
def inputEnergy (f : ZB) (L x : PTm n) : PTm n := ap2 (sumF (squareBody f)) L x

private theorem square_body_at (f : ZB) (i x : PTm n) :
    inst2 (squareBody f) i x = zabs (f.val i x) * zabs (f.val i x) := by
  simp only [squareBody, inst2, ZB.val, zabs, ad, PTm.subst_mul, PTm.subst_add, PTm.subst_monus]

private abbrev diagonal (f : ZB) : PTm 3 := eqb (var 0) (var 1) * inst2 (squareBody f) (var 0) (var 2)

private theorem diagonal_at (f : ZB) (i j x : PTm n) :
    inst3 (diagonal f) i j x = eqb i j * inst2 (squareBody f) i x := by
  simp only [diagonal, inst3, PTm.subst_mul, subst_eqb, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private abbrev diagonalFlat (f : ZB) := BlockSum.flatB (diagonal f)

private theorem diagonal_flat_at (f : ZB) (t L x : PTm n) :
    Γ ⊢[PRAAx] inst2 (diagonalFlat f) t (pairT L x) ≐
      eqb (quo t L) (rem t L) * (zabs (f.val (quo t L) x) * zabs (f.val (quo t L) x)) := by
  have read := BlockSum.flat_at (Γ := Γ) (diagonal f) t L x
  rwa [diagonal_at, square_body_at] at read

private theorem diagonal_row (f : ZB) (i L x : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] inst2 (oB (diagonal f)) i (pairT L x) ≐ inst2 (squareBody f) i x := by
  refine (oB_at (diagonal f) i L x).eqTrans
    (Foundations.SingleIndexSums.single_sum (rowB (diagonal f)) L i
      (inst2 (squareBody f) i x) (pairT i x) hi ?_)
  ipra_enter [_hj]
  rw [inst2_rowB]
  simp only [diagonal_at]
  exact congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl _)) (congrInst2 (squareBody f) (fst_pair _ _) (snd_pair _ _))

private theorem sum_diagonal (f : ZB) (L x : PTm n) (posL : Γ ⊢[PRAAx] L ≐ succ (pred L)) :
    Γ ⊢[PRAAx] ap2 (sumF (diagonalFlat f)) (L*L) (pairT L x) ≐ inputEnergy f L x := by
  refine (BlockSum.flatten (diagonal f) posL).eqTrans
    (sum_congr_bounded (oB (diagonal f)) (squareBody f) (pairT L x) x L ?_)
  ipra_enter [hi]
  exact diagonal_row f (var 0) (Syn.shift L) (Syn.shift x) hi

private abbrev scaledDiagonal (f : ZB) := SignedGridProduct.scaleBody (ZB.ofNat (diagonalFlat f))
private abbrev inputProduct (f : ZB) := SignedGridProduct.body f f

private def subtractBody (f g : ZB) : ZB := ⟨mixB f.pos g.neg, mixB f.neg g.pos⟩

private theorem toZ_subtract_at (f g : ZB) (i x y : PTm n) :
    ZT.toZ Γ ((subtractBody f g).val i (pairT x y)) = ZT.toZ Γ (f.val i x) - ZT.toZ Γ (g.val i y) := by
  simp only [ZB.toZ_val, subtractBody]
  rw [natEq (mix_at (Γ := Γ) f.pos g.neg i x y), natEq (mix_at (Γ := Γ) f.neg g.pos i x y)]
  ipra_simps
  ring

private theorem toZ_sum_subtract (f g : ZB) (N x y : PTm n) :
    ZT.toZ Γ ((subtractBody f g).sum N (pairT x y)) = ZT.toZ Γ (f.sum N x) - ZT.toZ Γ (g.sum N y) := by
  simp only [ZB.toZ_sum, subtractBody]
  rw [natEq (sum_mix (Γ := Γ) f.pos g.neg N x y), natEq (sum_mix (Γ := Γ) f.neg g.pos N x y)]
  ipra_simps
  ring

private abbrev expectedParam (p L x : PTm n) :=
  pairT (SignedGridProduct.scaleData (ZT.ofNat p) (pairT L x)) (pairT L (pairT x x))

private theorem near_delta (f : ZB) (p i L x : PTm n) :
    ZT.toZ Γ ((scaledDiagonal f).val i (SignedGridProduct.scaleData (ZT.ofNat p) (pairT L x))) =
      Groth.ι (Q.mk Γ (p * eqb (quo i L) (rem i L))) *
        (ZT.toZ Γ (f.val (quo i L) x) * ZT.toZ Γ (f.val (quo i L) x)) := by
  have scaled := SignedGridProduct.scale_body_at (Γ := Γ) (ZB.ofNat (diagonalFlat f)) i (pairT L x) (ZT.ofNat p)
  have first : ZT.toZ Γ ((scaledDiagonal f).val i (SignedGridProduct.scaleData (ZT.ofNat p) (pairT L x))) =
      ZT.toZ Γ (ZT.ofNat p * (ZB.ofNat (diagonalFlat f)).val i (pairT L x)) := by
    simp only [ZT.toZ]
    rw [natEq scaled.andE₁, natEq scaled.andE₂]
  rw [first, ZT.toZ_mul, ZT.toZ_ofNat, ZB.toZ_val, ZB.ofNat, natEq (diagonal_flat_at (Γ := Γ) f i L x)]
  have noNeg : inst2 (zero : PTm 2) i (pairT L x) = zero := by simp [inst2]
  rw [noNeg, Q.mk_zero, map_zero, sub_zero, Q.mk_mul, map_mul, zabs_sq]
  ipra_simps
  ring

private theorem product_value (f : ZB) (i L x : PTm n) :
    ZT.toZ Γ ((inputProduct f).val i (pairT L (pairT x x))) =
      ZT.toZ Γ (f.val (rem i L) x * f.val (quo i L) x) := by
  have read := SignedGridProduct.body_at (Γ := Γ) f f i L x x
  simp only [ZT.toZ]
  rw [natEq read.andE₁, natEq read.andE₂]

private theorem diagonal_weight (f : ZB) (j k x : PTm n) :
    Groth.ι (Q.mk Γ (eqb k j)) * (ZT.toZ Γ (f.val k x) * ZT.toZ Γ (f.val k x)) =
      Groth.ι (Q.mk Γ (eqb j k)) * ZT.toZ Γ (f.val j x * f.val k x) := by
  have proved : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (eqb k j) * (f.val k x * f.val k x)) (ZT.ofNat (eqb j k) * (f.val j x * f.val k x)) := by
    refine .orE (eq_or_ne j k) ?_ ?_
    · ipra_branch same
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, ZB.toZ_val]
      rw [natEq (eqb_of_eq same), natEq (eqb_of_eq same.eqSymm),
        natEq (congrInst2 f.pos same (.eqRefl x)), natEq (congrInst2 f.neg same (.eqRefl x))]
    · ipra_branch different
      have reverse : (neg (j ≐ k)) :: Γ ⊢[PRAAx] neg (k ≐ j) := .impI (.impE different.wk Prf.hyp0.eqSymm)
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq (eqb_of_ne different), natEq (eqb_of_ne reverse),
        Q.mk_zero, map_zero]
      ring
  have check := ZT.toZ_eq proved
  simpa only [ZT.toZ_mul, ZT.toZ_ofNat] using check

private theorem expected_at (f : ZB) (p i L x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) (posL : Γ ⊢[PRAAx] L ≐ succ (pred L))
    (count : Γ ⊢[PRAAx] le L p) (hi : Γ ⊢[PRAAx] lt i (L*L)) :
    Γ ⊢[PRAAx] ZT.eq ((gram (kernel f)).cols.val i (pairT p (pairT L (pairT p x))))
      ((subtractBody (scaledDiagonal f) (inputProduct f)).val i (expectedParam p L x)) := by
  apply ZT.derive
  rw [column_prime f p i L x hp odd posL count hi,
    toZ_subtract_at, near_delta f p i L x, product_value f i L x]
  simp only [Q.mk_mul, map_mul]
  have diagonal := congrArg (Groth.ι (Q.mk Γ p) * ·) (diagonal_weight (Γ := Γ) f (rem i L) (quo i L) x)
  linear_combination -diagonal

/-- Exact prime energy balance, before discarding the nonnegative squared input sum. -/
theorem energy_balance (f : ZB) (p L x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) (posL : Γ ⊢[PRAAx] L ≐ succ (pred L)) (count : Γ ⊢[PRAAx] le L p) :
    Γ ⊢[PRAAx] energy (kernel f) L p (pairT p x) + zabs (f.sum L x)*zabs (f.sum L x) ≐ p*inputEnergy f L x := by
  let src := pairT p (pairT L (pairT p x))
  let dst := expectedParam p L x
  have columns := ZB.toZ_sum_congr (Γ := Γ) (gram (kernel f)).cols
    (subtractBody (scaledDiagonal f) (inputProduct f)) src dst (L*L) (by
      ipra_enter [hi] with [hp, odd, posL, count] using [src, dst, expectedParam, SignedGridProduct.scaleData,
        ZT.ofNat, Fermat.subst_prime]
      exact expected_at f (Syn.shift p) (var 0) (Syn.shift L) (Syn.shift x) hp odd posL count hi)
  apply deriveNat
  rw [Q.mk_add, map_add, energy_eq_gram (Γ := Γ) (kernel f) L p (pairT p x) posL, columns,
    toZ_sum_subtract, SignedGridProduct.toZ_sum_scale, ZT.toZ_ofNat, ZB.toZ_sum_ofNat,
    natEq (sum_diagonal (Γ := Γ) f L x posL), SignedGridProduct.sum_eq f f L L x x posL, zabs_sq]
  ipra_simps
  ring

/-- The complete prime convolution energy is at most the prime times the input energy. -/
theorem energy_le (f : ZB) (p L x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) (posL : Γ ⊢[PRAAx] L ≐ succ (pred L)) (count : Γ ⊢[PRAAx] le L p) :
    Γ ⊢[PRAAx] le (energy (kernel f) L p (pairT p x)) (p*inputEnergy f L x) := by
  have balance := energy_balance f p L x hp odd posL count
  ipra_le! with [balance]

#print axioms energy_balance
#print axioms energy_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiPrimeEnergy
