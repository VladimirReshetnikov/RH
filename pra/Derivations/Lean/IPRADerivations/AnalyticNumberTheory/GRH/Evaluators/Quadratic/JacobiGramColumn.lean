import IPRADerivations.Analysis.LinearAlgebra.Gram.FiniteGramEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CrtProductSum
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiCorrelationComposition

/-!
# The Gram columns of a weighted Jacobi kernel

The matrix entry in row `u` and column `j` is the value of the literal
Jacobi evaluator at `u+j`, times an arbitrary signed input at `j`.
Each Gram column sum factors as the input product times the unweighted
complete Jacobi correlation. At an odd prime the latter is the diagonal
entry `p` minus one, which gives the requisite quadratic-form identity.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiGramColumn

open_ipra
open FiniteGramEnergy (entry gram gram_product_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The signed value of the literal Jacobi evaluator. -/
abbrev character (m x : PTm n) : ZT n := ⟨JacobiCharacter.positive m x, JacobiCharacter.negative m x⟩

private abbrev kernelCharacter : ZT 3 := character (fstT (var 2)) (var 0 + var 1)
private abbrev kernelWeight (f : ZB) : ZT 3 := f.val (var 1) (sndT (var 2))

/-- The literal weighted Jacobi matrix, with parameter `⟨m,x⟩`. -/
def kernel (f : ZB) : ZB3 :=
  ⟨(kernelCharacter * kernelWeight f).pos, (kernelCharacter * kernelWeight f).neg⟩

private theorem product_pos (a b : ZT n) : (a*b).pos = a.pos*b.pos+a.neg*b.neg := rfl
private theorem product_neg (a b : ZT n) : (a*b).neg = a.pos*b.neg+a.neg*b.pos := rfl

private theorem toZ_parts {a b : ZT n} (p : Γ ⊢[PRAAx] a.pos ≐ b.pos) (q : Γ ⊢[PRAAx] a.neg ≐ b.neg) :
    ZT.toZ Γ a = ZT.toZ Γ b := by
  simp only [ZT.toZ]
  rw [natEq p, natEq q]

private theorem character_congr (m : PTm n) {a b : PTm n} (same : Γ ⊢[PRAAx] a ≐ b) :
    ZT.toZ Γ (character m a) = ZT.toZ Γ (character m b) := by
  apply toZ_parts
  · ipra_congr (JacobiCharacter.positive (var 0) (var 1) : PTm 2)
      with [.eqRefl m, same] using [JacobiCharacter.subst_positive]
  · ipra_congr (JacobiCharacter.negative (var 0) (var 1) : PTm 2)
      with [.eqRefl m, same] using [JacobiCharacter.subst_negative]

/-- Read both natural parts of a weighted entry before taking their signed difference. -/
theorem kernel_parts_at (f : ZB) (m u j x : PTm n) :
    let a := entry (kernel f) u j (pairT m x)
    let b := character m (u+j) * f.val j x
    Γ ⊢[PRAAx] (a.pos ≐ b.pos) ⋏ (a.neg ≐ b.neg) := by
  have readPos : Γ ⊢[PRAAx] JacobiCharacter.positive (fstT (pairT m x)) (u+j) ≐ JacobiCharacter.positive m (u+j) := by
    ipra_congr (JacobiCharacter.positive (var 0) (var 1) : PTm 2)
      with [fst_pair _ _, .eqRefl (u+j)] using [JacobiCharacter.subst_positive]
  have readNeg : Γ ⊢[PRAAx] JacobiCharacter.negative (fstT (pairT m x)) (u+j) ≐ JacobiCharacter.negative m (u+j) := by
    ipra_congr (JacobiCharacter.negative (var 0) (var 1) : PTm 2)
      with [fst_pair _ _, .eqRefl (u+j)] using [JacobiCharacter.subst_negative]
  refine .andI ?_ ?_
  · change Γ ⊢[PRAAx] Syn.subst ![u,j,pairT m x] ((kernelCharacter * kernelWeight f).pos) ≐ _
    change Γ ⊢[PRAAx] Syn.subst ![u,j,pairT m x]
      (JacobiCharacter.positive (fstT (var 2)) (var 0+var 1) * inst2 f.pos (var 1) (sndT (var 2)) +
        JacobiCharacter.negative (fstT (var 2)) (var 0+var 1) * inst2 f.neg (var 1) (sndT (var 2))) ≐ _
    simp only [PTm.subst_mul, PTm.subst_add, JacobiCharacter.subst_positive, JacobiCharacter.subst_negative,
      subst_inst2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact congrAdd (congrMul readPos (congrInst2 f.pos (.eqRefl j) (snd_pair _ _)))
      (congrMul readNeg (congrInst2 f.neg (.eqRefl j) (snd_pair _ _)))
  · change Γ ⊢[PRAAx] Syn.subst ![u,j,pairT m x] ((kernelCharacter * kernelWeight f).neg) ≐ _
    change Γ ⊢[PRAAx] Syn.subst ![u,j,pairT m x]
      (JacobiCharacter.positive (fstT (var 2)) (var 0+var 1) * inst2 f.neg (var 1) (sndT (var 2)) +
        JacobiCharacter.negative (fstT (var 2)) (var 0+var 1) * inst2 f.pos (var 1) (sndT (var 2))) ≐ _
    simp only [PTm.subst_mul, PTm.subst_add, JacobiCharacter.subst_positive, JacobiCharacter.subst_negative,
      subst_inst2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact congrAdd (congrMul readPos (congrInst2 f.neg (.eqRefl j) (snd_pair _ _)))
      (congrMul readNeg (congrInst2 f.pos (.eqRefl j) (snd_pair _ _)))

/-- Read a literal weighted entry as the product of its character and input values. -/
theorem kernel_at (f : ZB) (m u j x : PTm n) :
    ZT.toZ Γ (entry (kernel f) u j (pairT m x)) = ZT.toZ Γ (character m (u+j) * f.val j x) := by
  have parts := kernel_parts_at (Γ := Γ) f m u j x
  exact toZ_parts parts.andE₁ parts.andE₂

private def correlation (m j k : PTm n) : ZT n :=
  ⟨JacobiCorrelationComposition.positive m j k, JacobiCorrelationComposition.negative m j k⟩

private abbrev correlationData (m j k : PTm n) := pairT m (pairT j k)
private abbrev corrBody := JacobiCorrelationComposition.signedBody

private theorem gram_term (f : ZB) (m u i L x : PTm n) :
    let j := rem i L
    let k := quo i L
    let cols : ZB := ⟨colB (gram (kernel f)).pos, colB (gram (kernel f)).neg⟩
    let w := f.val j x * f.val k x
    Γ ⊢[PRAAx] ZT.eq (cols.val u (pairT i (pairT L (pairT m x))))
      ((SignedGridProduct.scaleBody corrBody).val u (SignedGridProduct.scaleData w (correlationData m j k))) := by
  intro j k cols w
  let values := entry (kernel f) u j (pairT m x) * entry (kernel f) u k (pairT m x)
  have parts := gram_product_at (Γ := Γ) (kernel f) u i L (pairT m x)
  have fromColumn (s : PTm 3) : Γ ⊢[PRAAx] inst2 (colB s) u (pairT i (pairT L (pairT m x))) ≐
      inst3 s u i (pairT L (pairT m x)) := by
    rw [inst2_colB]
    exact congrInst3 s (.eqRefl u) (fst_pair _ _) (snd_pair _ _)
  have source : ZT.toZ Γ (cols.val u (pairT i (pairT L (pairT m x)))) = ZT.toZ Γ values :=
    toZ_parts ((fromColumn _).eqTrans parts.andE₁) ((fromColumn _).eqTrans parts.andE₂)
  have scale := SignedGridProduct.scale_body_at (Γ := Γ) corrBody u (correlationData m j k) w
  have target := toZ_parts scale.andE₁ scale.andE₂
  have corr := JacobiCorrelationComposition.signed_body_at (Γ := Γ) m j k u
  have readCorr : ZT.toZ Γ (corrBody.val u (correlationData m j k)) =
      ZT.toZ Γ (character m (j+u) * character m (k+u)) := toZ_parts corr.andE₁ corr.andE₂
  have jSwap := character_congr m (add_comm (Γ := Γ) u j)
  have kSwap := character_congr m (add_comm (Γ := Γ) u k)
  apply ZT.derive
  rw [source, target]
  simp only [ZT.toZ_mul, values, w]
  rw [kernel_at f m u j x, kernel_at f m u k x, readCorr]
  simp only [ZT.toZ_mul, jSwap, kSwap]
  ring

/-- The weighted column of the Gram sum factors through the literal complete correlation. -/
theorem column_eq (f : ZB) (m i L x : PTm n) :
    let j := rem i L
    let k := quo i L
    ZT.toZ Γ ((gram (kernel f)).cols.val i (pairT m (pairT L (pairT m x)))) =
      ZT.toZ Γ (f.val j x * f.val k x) * ZT.toZ Γ (correlation m j k) := by
  intro j k
  let g := gram (kernel f)
  let w := f.val j x * f.val k x
  let cols : ZB := ⟨colB g.pos, colB g.neg⟩
  let src := pairT i (pairT L (pairT m x))
  let dst := SignedGridProduct.scaleData w (correlationData m j k)
  have entryRead : ZT.toZ Γ (g.cols.val i (pairT m (pairT L (pairT m x)))) = ZT.toZ Γ (cols.sum m src) :=
    toZ_parts (pB_at g.pos i m (pairT L (pairT m x))) (pB_at g.neg i m (pairT L (pairT m x)))
  have foldRead := ZB.toZ_sum_congr (Γ := Γ) cols (SignedGridProduct.scaleBody corrBody) src dst m
    (by
      ipra_enter [_hu] using [src, dst, SignedGridProduct.scaleData, w, j, k, correlationData, ZB.val,
        ZT.subst, product_pos, product_neg]
      exact gram_term f (Syn.shift m) (var 0) (Syn.shift i) (Syn.shift L) (Syn.shift x))
  exact entryRead.trans (foldRead.trans (SignedGridProduct.toZ_sum_scale corrBody m (correlationData m j k) w))

/-- The weighted complete Gram entry at an odd prime is the input product times `p * [j = k] − 1`. -/
theorem column_prime (f : ZB) (p i L x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) (posL : Γ ⊢[PRAAx] L ≐ succ (pred L))
    (count : Γ ⊢[PRAAx] le L p) (hi : Γ ⊢[PRAAx] lt i (L*L)) :
    let j := rem i L
    let k := quo i L
    ZT.toZ Γ ((gram (kernel f)).cols.val i (pairT p (pairT L (pairT p x)))) =
      ZT.toZ Γ (f.val j x * f.val k x) * (Groth.ι (Q.mk Γ (p*eqb j k)) - 1) := by
  intro j k
  have posP := Common.pos_of_two_le hp.andE₁
  have hj := le_trans (AnalyticNumberTheory.Multiplicative.rem_lt' posL i) count
  have hk := le_trans (Division.quo_lt_of_lt_mul posL hi) count
  have indicator := Common.congrEqb (Division.div_mod_of_lt posP hj).andE₂ (Division.div_mod_of_lt posP hk).andE₂
  have prime := JacobiCorrelationComposition.correlation_prime p j k hp odd
  have balance := natEq (prime.eqTrans (congrAdd (.eqRefl _) (congrMul (.eqRefl p) indicator)))
  have value : ZT.toZ Γ (correlation p j k) = Groth.ι (Q.mk Γ (p*eqb j k)) - 1 := by
    simp only [correlation, ZT.toZ]
    simp only [Q.mk_add, map_add, one, Q.mk_one, map_one] at balance
    linear_combination balance
  exact (column_eq (Γ := Γ) f p i L x).trans (congrArg (ZT.toZ Γ (f.val j x * f.val k x) * ·) value)

#print axioms kernel_parts_at
#print axioms kernel_at
#print axioms column_eq
#print axioms column_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiGramColumn
