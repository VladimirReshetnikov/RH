import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiCharacter
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiCrtCorrelation
import IPRADerivations.Foundations.SignedSums

/-!
# Complete correlations of the literal Jacobi evaluator

The same two sign bodies describe the correlation at every denominator.
For positive coprime denominators the local sums combine through CRT.
The argument reduces the summation index to the local residue in each
factor, while the two offsets may be arbitrary natural terms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiCorrelationComposition

open_ipra
open CrtProductSum (productBody product_body_at sum_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Positive part of a product of two values of the literal Jacobi evaluator. -/
def rowPositive (m x y : PTm n) : PTm n :=
  JacobiCharacter.positive m x * JacobiCharacter.positive m y +
    JacobiCharacter.negative m x * JacobiCharacter.negative m y

/-- Negative part of a product of two values of the literal Jacobi evaluator. -/
def rowNegative (m x y : PTm n) : PTm n :=
  JacobiCharacter.positive m x * JacobiCharacter.negative m y +
    JacobiCharacter.negative m x * JacobiCharacter.positive m y

ipra_subst rowPositive
ipra_subst rowNegative

private abbrev posBody : PTm 2 :=
  rowPositive (fstT (var 1)) (fstT (sndT (var 1)) + var 0) (sndT (sndT (var 1)) + var 0)

private abbrev negBody : PTm 2 :=
  rowNegative (fstT (var 1)) (fstT (sndT (var 1)) + var 0) (sndT (sndT (var 1)) + var 0)

/-- The two parts of a signed correlation row, with parameter `⟨m,⟨a,b⟩⟩`. -/
def signedBody : ZB := ⟨posBody, negBody⟩

private abbrev data (m a b : PTm n) := pairT m (pairT a b)

/-- Sum of the positive correlation parts over a full period. -/
def positive (m a b : PTm n) : PTm n := ap2 (sumF posBody) m (data m a b)

/-- Sum of the negative correlation parts over a full period. -/
def negative (m a b : PTm n) : PTm n := ap2 (sumF negBody) m (data m a b)

private theorem pos_body_at (m a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 posBody i (data m a b) ≐ rowPositive m (a+i) (b+i) := by
  simp only [inst2, subst_rowPositive, subst_fstT, subst_sndT, PTm.subst_add,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (rowPositive (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair _ _, congrAdd ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)) (.eqRefl i),
      congrAdd ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)) (.eqRefl i)] using [subst_rowPositive]

private theorem neg_body_at (m a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 negBody i (data m a b) ≐ rowNegative m (a+i) (b+i) := by
  simp only [inst2, subst_rowNegative, subst_fstT, subst_sndT, PTm.subst_add,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (rowNegative (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair _ _, congrAdd ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)) (.eqRefl i),
      congrAdd ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)) (.eqRefl i)] using [subst_rowNegative]

/-- Read the positive and negative parts of one correlation row. -/
theorem signed_body_at (m a b i : PTm n) :
    let row := signedBody.val i (pairT m (pairT a b))
    Γ ⊢[PRAAx] (row.pos ≐ rowPositive m (a+i) (b+i)) ⋏ (row.neg ≐ rowNegative m (a+i) (b+i)) :=
  .andI (pos_body_at m a b i) (neg_body_at m a b i)

private theorem row_product (m N x y : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] (rowPositive (m*N) x y ≐ rowPositive m x y*rowPositive N x y +
      rowNegative m x y*rowNegative N x y) ⋏
      (rowNegative (m*N) x y ≐ rowPositive m x y*rowNegative N x y +
        rowNegative m x y*rowPositive N x y) := by
  have left := JacobiCharacter.denominator_product m N x hm hN
  have right := JacobiCharacter.denominator_product m N y hm hN
  exact .andI ((congrAdd (congrMul left.andE₁ right.andE₁) (congrMul left.andE₂ right.andE₂)).eqTrans
      (by unfold rowPositive rowNegative; ipra_ring))
    ((congrAdd (congrMul left.andE₁ right.andE₂) (congrMul left.andE₂ right.andE₁)).eqTrans
      (by unfold rowPositive rowNegative; ipra_ring))

private theorem local_row (m a b i : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] (rowPositive m (a+i) (b+i) ≐ inst2 posBody (rem i m) (data m a b)) ⋏
      (rowNegative m (a+i) (b+i) ≐ inst2 negBody (rem i m) (data m a b)) := by
  have idx := (Division.rem_idempotent (x := i) hm).eqSymm
  have left := JacobiCharacter.congr_argument hm (rem_add_congr hm (.eqRefl (rem a m)) idx)
  have right := JacobiCharacter.congr_argument hm (rem_add_congr hm (.eqRefl (rem b m)) idx)
  exact .andI ((congrAdd (congrMul left.andE₁ right.andE₁) (congrMul left.andE₂ right.andE₂)).eqTrans
      (pos_body_at m a b (rem i m)).eqSymm)
    ((congrAdd (congrMul left.andE₁ right.andE₂) (congrMul left.andE₂ right.andE₁)).eqTrans
      (neg_body_at m a b (rem i m)).eqSymm)

private abbrev productData (m N a b : PTm n) := pairT (pairT m N) (pairT (data m a b) (data N a b))

private abbrev crtPosBody := JacobiCrtCorrelation.positiveBody posBody negBody posBody negBody
private abbrev crtNegBody := JacobiCrtCorrelation.negativeBody posBody negBody posBody negBody

private theorem crt_rows (m N a b i : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] (inst2 posBody i (data (m*N) a b) ≐ inst2 crtPosBody i (productData m N a b)) ⋏
      (inst2 negBody i (data (m*N) a b) ≐ inst2 crtNegBody i (productData m N a b)) := by
  have composite := row_product m N (a+i) (b+i) hm hN
  have left := local_row m a b i hm
  have right := local_row N a b i hN
  have pp := product_body_at (Γ := Γ) posBody posBody i m N (data m a b) (data N a b)
  have nn := product_body_at (Γ := Γ) negBody negBody i m N (data m a b) (data N a b)
  have pn := product_body_at (Γ := Γ) posBody negBody i m N (data m a b) (data N a b)
  have np := product_body_at (Γ := Γ) negBody posBody i m N (data m a b) (data N a b)
  unfold crtPosBody crtNegBody JacobiCrtCorrelation.positiveBody JacobiCrtCorrelation.negativeBody
  rw [inst2_addBody, inst2_addBody]
  exact .andI ((pos_body_at (m*N) a b i).eqTrans (composite.andE₁.eqTrans
      ((congrAdd (congrMul left.andE₁ right.andE₁) (congrMul left.andE₂ right.andE₂)).eqTrans
        (congrAdd pp nn).eqSymm)))
    ((neg_body_at (m*N) a b i).eqTrans (composite.andE₂.eqTrans
      ((congrAdd (congrMul left.andE₁ right.andE₂) (congrMul left.andE₂ right.andE₁)).eqTrans
        (congrAdd pn np).eqSymm)))

/-- Each sign sum at a product of coprime denominators factors through the local sign sums. -/
theorem correlation_coprime (m N a b : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (coprime : Γ ⊢[PRAAx] gcd m N ≐ one) :
    Γ ⊢[PRAAx] (positive (m*N) a b ≐ positive m a b*positive N a b+negative m a b*negative N a b) ⋏
      (negative (m*N) a b ≐ positive m a b*negative N a b+negative m a b*positive N a b) := by
  have positiveTransport : Γ ⊢[PRAAx] positive (m*N) a b ≐ ap2 (sumF crtPosBody) (m*N) (productData m N a b) := by
    refine sum_congr_bounded posBody crtPosBody (data (m*N) a b) (productData m N a b) (m*N) ?_
    ipra_enter [_hi] with [hm, hN] using [productData, data]
    exact (crt_rows (Syn.shift m) (Syn.shift N) (Syn.shift a) (Syn.shift b) (var 0) hm hN).andE₁
  have negativeTransport : Γ ⊢[PRAAx] negative (m*N) a b ≐ ap2 (sumF crtNegBody) (m*N) (productData m N a b) := by
    refine sum_congr_bounded negBody crtNegBody (data (m*N) a b) (productData m N a b) (m*N) ?_
    ipra_enter [_hi] with [hm, hN] using [productData, data]
    exact (crt_rows (Syn.shift m) (Syn.shift N) (Syn.shift a) (Syn.shift b) (var 0) hm hN).andE₂
  have factor (f g : PTm 2) := sum_product f g m N (data m a b) (data N a b) hm hN coprime
  exact .andI (positiveTransport.eqTrans
      ((sum_add _ _ (m*N) (productData m N a b)).eqTrans
        (congrAdd (factor posBody posBody) (factor negBody negBody))))
    (negativeTransport.eqTrans ((sum_add _ _ (m*N) (productData m N a b)).eqTrans
      (congrAdd (factor posBody negBody) (factor negBody posBody))))

/-- The complete correlation at denominator one is one. -/
theorem correlation_one (a b : PTm n) :
    Γ ⊢[PRAAx] (positive one a b ≐ one) ⋏ (negative one a b ≐ zero) := by
  have left := JacobiCharacter.one_parts (Γ := Γ) (a+zero)
  have right := JacobiCharacter.one_parts (Γ := Γ) (b+zero)
  have rp : Γ ⊢[PRAAx] rowPositive one (a+zero) (b+zero) ≐ one :=
    (congrAdd (congrMul left.andE₁ right.andE₁) (congrMul left.andE₂ right.andE₂)).eqTrans (by ipra_ring)
  have rm : Γ ⊢[PRAAx] rowNegative one (a+zero) (b+zero) ≐ zero :=
    (congrAdd (congrMul left.andE₁ right.andE₂) (congrMul left.andE₂ right.andE₁)).eqTrans (by ipra_ring)
  exact .andI ((sum_singleton posBody (data one a b)).eqTrans ((pos_body_at one a b zero).eqTrans rp))
    ((sum_singleton negBody (data one a b)).eqTrans ((neg_body_at one a b zero).eqTrans rm))

private theorem prime_rows (p a b i : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] (inst2 posBody i (data p a b) ≐
      inst2 LegendreCorrelation.pairPosBody i (data p (rem a p) (rem b p))) ⋏
      (inst2 negBody i (data p a b) ≐
        inst2 LegendreCorrelation.pairNegBody i (data p (rem a p) (rem b p))) := by
  have pos := Common.pos_of_two_le hp.andE₁
  have first : Γ ⊢[PRAAx] rem (a+i) p ≐ rem (rem a p+i) p :=
    rem_add_congr pos (Division.rem_idempotent pos).eqSymm (.eqRefl (rem i p))
  have second : Γ ⊢[PRAAx] rem (b+i) p ≐ rem (rem b p+i) p :=
    rem_add_congr pos (Division.rem_idempotent pos).eqSymm (.eqRefl (rem i p))
  have left := JacobiCharacter.congr_argument pos first
  have right := JacobiCharacter.congr_argument pos second
  have lp := JacobiCharacter.prime_parts p (rem a p+i) hp
  have rp := JacobiCharacter.prime_parts p (rem b p+i) hp
  have P := left.andE₁.eqTrans lp.andE₁
  have M := left.andE₂.eqTrans lp.andE₂
  have U := right.andE₁.eqTrans rp.andE₁
  have V := right.andE₂.eqTrans rp.andE₂
  exact .andI ((pos_body_at p a b i).eqTrans
      ((congrAdd (congrMul P U) (congrMul M V)).eqTrans
        (LegendreCorrelation.pair_pos_body_at p (rem a p) (rem b p) i).eqSymm))
    ((neg_body_at p a b i).eqTrans
      ((congrAdd (congrMul P V) (congrMul M U)).eqTrans
        (LegendreCorrelation.pair_neg_body_at p (rem a p) (rem b p) i).eqSymm))

/-- The prime factor is the complete Legendre correlation at the reduced offsets. -/
theorem correlation_prime (p a b : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] positive p a b+one ≐ negative p a b+p*eqb (rem a p) (rem b p) := by
  have pos := Common.pos_of_two_le hp.andE₁
  have liftPositive : Γ ⊢[PRAAx] positive p a b ≐ LegendreCorrelation.pairPositive p (rem a p) (rem b p) := by
    refine sum_congr_bounded posBody LegendreCorrelation.pairPosBody (data p a b) (data p (rem a p) (rem b p)) p ?_
    ipra_enter [_hi] with [hp] using [data, Fermat.subst_prime]
    exact (prime_rows (Syn.shift p) (Syn.shift a) (Syn.shift b) (var 0) hp).andE₁
  have liftNegative : Γ ⊢[PRAAx] negative p a b ≐ LegendreCorrelation.pairNegative p (rem a p) (rem b p) := by
    refine sum_congr_bounded negBody LegendreCorrelation.pairNegBody (data p a b) (data p (rem a p) (rem b p)) p ?_
    ipra_enter [_hi] with [hp] using [data, Fermat.subst_prime]
    exact (prime_rows (Syn.shift p) (Syn.shift a) (Syn.shift b) (var 0) hp).andE₂
  have pair := LegendreCorrelation.pair_correlation p (rem a p) (rem b p) hp odd
    (AnalyticNumberTheory.Multiplicative.rem_lt' pos a) (AnalyticNumberTheory.Multiplicative.rem_lt' pos b)
  exact (congrAdd liftPositive (.eqRefl one)).eqTrans (pair.eqTrans (congrAdd liftNegative.eqSymm (.eqRefl _)))

#print axioms correlation_coprime
#print axioms correlation_one
#print axioms correlation_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiCorrelationComposition
