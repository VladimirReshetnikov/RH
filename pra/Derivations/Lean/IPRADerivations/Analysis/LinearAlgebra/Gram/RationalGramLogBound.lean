import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteHadamard
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate

/-!
# General Logarithmic Gram Determinant Bounds

General iPRA logarithmic determinant estimates (`D·log|det(Yᵀ H Y)| ≤ γ`) outside `GRH/`:

- Two-cohort framed and coordinate Gram logarithmic bounds (`framed_under`, `gram_under`,
  `certified_under`, `factored_under`).
- Per-column rational cap logarithmic bounds (`framed_column_under`, `certified_column_under`,
  `factored_column_under`) and their finite-product sum specializations (`certified_column_sum_under`,
  `factored_column_sum_under`).
- Direct symmetric positive-definite Gram logarithmic bounds (`symmetric_positive_gram_under`,
  `symmetric_positive_gram_sum_under`) combining `RationalPositiveDefiniteHadamard` with
  `RationalLogarithmRate.under_natProd`.
-/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalGramLogBound

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalFiniteProduct (qprod)
open GaussianScalarDeterminant (scalarDet)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalGaussianEmbedding (embed)
open RationalGramBound (ratio gram_bounded)
open RationalGramCertificate (sameCells factored_frame factored_nonzero)
open RationalGramColumnBound (ratioBody positiveDens natProd framed_column_bounded)
open RationalGramDiagonal (positiveWeights certified certified_frame certified_nonzero)
open RationalGramFrame (framed framed_bounded)
open RationalGramHadamard (weight)
open RationalLogarithmRate (under under_weaken rational_under product power under_natProd)
open RationalPositiveDefiniteHadamard (gramDiagonalCaps symmetric_positive_gram_bounded)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RowGramColumnHadamard (columnCaps)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedGram (weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The price of the product of the two caps with their column counts. -/
private theorem caps_under {a b c e D : PTm n} {α β : ZT n} (r k : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (left : Γ ⊢[PRAAx] under a b D α) (right : Γ ⊢[PRAAx] under c e D β) :
    Γ ⊢[PRAAx] under (pw a r * pw c k) (pw b r * pw e k) D (ZT.ofNat r * α + ZT.ofNat k * β) :=
  product hD (power r hD left) (power k hD right)

/-- If `D·log(a/b') ≤ α` and `D·log(c/e) ≤ β` for the caps of the framed
columns, then `D·log|Q| ≤ r·α + (m - r)·β` for `Q = det(Yᵀ H Y)`. -/
theorem framed_under (w : PTm 2) (A H Y b m r x a b' c e D : PTm n) (α β : ZT n)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ scalarDet (weightedGram w A b m x) m)
    (hr : Γ ⊢[PRAAx] le r m)
    (hQ : Γ ⊢[PRAAx] nonzero (determinant (gramMatrix H Y m) m))
    (short : Γ ⊢[PRAAx] shortColumns w (framed A Y b m) b r x (ratio a b'))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed A Y b m) b m r x (ratio c e))
    (left : Γ ⊢[PRAAx] under a b' D α) (right : Γ ⊢[PRAAx] under c e D β) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] under (zabs (numeratorOf Q)) (denominatorOf Q) D
      (ZT.ofNat r * α + ZT.ofNat (monus m r) * β) := by
  intro Q
  exact rational_under Q _ _ D _ hQ
    (framed_bounded w A H Y b m r x a b' c e hb hH hr left.andE₁.andE₂ right.andE₁.andE₂
      short aux)
    (caps_under r (monus m r) hD left right)

/-- The same price in the coordinate case, where `det H` is the product
of the weights. -/
theorem gram_under (w : PTm 2) (H Y m r x a b c e D : PTm n) (α β : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ qprod (weight w) m x)
    (hr : Γ ⊢[PRAAx] le r m)
    (hQ : Γ ⊢[PRAAx] nonzero (determinant (gramMatrix H Y m) m))
    (short : Γ ⊢[PRAAx] shortColumns w (matrix Y m m) m r x (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (matrix Y m m) m m r x (ratio c e))
    (left : Γ ⊢[PRAAx] under a b D α) (right : Γ ⊢[PRAAx] under c e D β) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] under (zabs (numeratorOf Q)) (denominatorOf Q) D
      (ZT.ofNat r * α + ZT.ofNat (monus m r) * β) := by
  intro Q
  exact rational_under Q _ _ D _ hQ
    (gram_bounded w H Y m r x a b c e hm hH hr left.andE₁.andE₂ right.andE₁.andE₂ short aux)
    (caps_under r (monus m r) hD left right)

/-- The metric `Lᵀ D₀ L` with positive weights: the determinant `Q` of
`Yᵀ (Lᵀ D₀ L) Y` is not zero, and `D·log|Q| ≤ γ` for every `γ` above
the sum of the column prices. The caps bound the columns of `L Y`. -/
theorem certified_under (w : PTm 2) (L Y m s x a b c e D : PTm n) (α β γ : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] le s m)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (short : Γ ⊢[PRAAx] shortColumns w (framed (matrix L m m) Y m m) m s x (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed (matrix L m m) Y m m) m m s x (ratio c e))
    (left : Γ ⊢[PRAAx] under a b D α) (right : Γ ⊢[PRAAx] under c e D β)
    (sum : Γ ⊢[PRAAx] zle (ZT.ofNat s * α + ZT.ofNat (monus m s) * β) γ) :
    let Q := determinant (gramMatrix (certified w L m x) Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  intro Q
  have hH := certified_nonzero w L m x pos hL
  have hQ := (gram_matrix_value two (certified w L m x) Y m
    LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.prime_two hH hY).andE₁
  exact .andI hQ (under_weaken hD (framed_under w (matrix L m m) (certified w L m x) Y m m s x
    a b c e D α β hm hD (certified_frame w L m x) hs hQ short aux left right) sum)

/-- A metric with a cellwise certificate `H = Lᵀ D₀ L`: `Q = det(Yᵀ H Y)` is not zero,
and `D·log|Q| ≤ γ` for every `γ` above the sum of the column prices. The caps bound
the columns of `L Y`. -/
theorem factored_under (w : PTm 2) (H L Y m s x a b c e D : PTm n) (α β γ : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] le s m)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (short : Γ ⊢[PRAAx] shortColumns w (framed (matrix L m m) Y m m) m s x (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed (matrix L m m) Y m m) m m s x (ratio c e))
    (left : Γ ⊢[PRAAx] under a b D α) (right : Γ ⊢[PRAAx] under c e D β)
    (sum : Γ ⊢[PRAAx] zle (ZT.ofNat s * α + ZT.ofNat (monus m s) * β) γ) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  intro Q
  have hH := factored_nonzero w H L m x cert pos hL
  have hQ := (gram_matrix_value two H Y m
    LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.prime_two hH hY).andE₁
  exact .andI hQ (under_weaken hD (framed_under w (matrix L m m) H Y m m s x
    a b c e D α β hm hD (factored_frame w H L m x cert) hs hQ short aux left right) sum)

/-- Framed logarithmic size bound from per-column rational caps `a(i, y) / d(i, y)`
whose product `(∏ a) / (∏ d)` satisfies `D·log((∏ a)/(∏ d)) ≤ α`. -/
theorem framed_column_under (w a d : PTm 2) (A H Y b m x y D : PTm n) (α : ZT n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ scalarDet (weightedGram w A b m x) m)
    (hQ : Γ ⊢[PRAAx] nonzero (determinant (gramMatrix H Y m) m))
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed A Y b m) b m x y)
    (rate : Γ ⊢[PRAAx] under (natProd a m y) (natProd d m y) D α) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] under (zabs (numeratorOf Q)) (denominatorOf Q) D α := by
  intro Q
  exact rational_under Q (natProd a m y) (natProd d m y) D α hQ
    (framed_column_bounded w a d A H Y b m x y hb hH hd hCaps) rate

/-- Certified logarithmic size bound for `Q = det(Yᵀ (Lᵀ D₀ L) Y)` from per-column
caps bounding the columns of `L Y`. -/
theorem certified_column_under (w a d : PTm 2) (L Y m x y D : PTm n) (α γ : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed (matrix L m m) Y m m) m m x y)
    (rate : Γ ⊢[PRAAx] under (natProd a m y) (natProd d m y) D α)
    (hγ : Γ ⊢[PRAAx] zle α γ) :
    let Q := determinant (gramMatrix (certified w L m x) Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  intro Q
  have hH := certified_nonzero w L m x pos hL
  have hQ := (gram_matrix_value two (certified w L m x) Y m
    LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.prime_two hH hY).andE₁
  exact .andI hQ (under_weaken hD (framed_column_under w a d (matrix L m m)
    (certified w L m x) Y m m x y D α hm (certified_frame w L m x) hQ hd hCaps rate) hγ)

/-- Factored logarithmic size bound for `Q = det(Yᵀ H Y)` with cellwise
certificate `H = Lᵀ D₀ L`. -/
theorem factored_column_under (w a d : PTm 2) (H L Y m x y D : PTm n) (α γ : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed (matrix L m m) Y m m) m m x y)
    (rate : Γ ⊢[PRAAx] under (natProd a m y) (natProd d m y) D α)
    (hγ : Γ ⊢[PRAAx] zle α γ) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  intro Q
  have hH := factored_nonzero w H L m x cert pos hL
  have hQ := (gram_matrix_value two H Y m
    LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.prime_two hH hY).andE₁
  exact .andI hQ (under_weaken hD (framed_column_under w a d (matrix L m m)
    H Y m m x y D α hm (factored_frame w H L m x cert) hQ hd hCaps rate) hγ)

/-- Direct positive-definite Gram logarithmic bound: when `H` is symmetric with positive
pivots, `det Y ≠ 0`, and `(Yᵀ H Y)_{i,i} ≤ a(i, y) / d(i, y)` with `D·log((∏ a)/(∏ d)) ≤ α ≤ γ`,
conclude `Q = det(Yᵀ H Y) ≠ 0` and `D·log|Q| ≤ γ`. -/
theorem symmetric_positive_gram_under (a d : PTm 2) (H Y m y D : PTm n) (α γ : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps (ratioBody a d) (gramMatrix H Y m) m y)
    (rate : Γ ⊢[PRAAx] under (natProd a m y) (natProd d m y) D α)
    (hγ : Γ ⊢[PRAAx] zle α γ) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  intro Q
  have hH := symmetric_positive_nonzero H m hSym hPos
  have hQ := (gram_matrix_value two H Y m
    LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.prime_two hH hY).andE₁
  exact .andI hQ (under_weaken hD
    (rational_under Q (natProd a m y) (natProd d m y) D α hQ
      (symmetric_positive_gram_bounded a d H Y m y hSym hPos hd hCaps) rate) hγ)

/-- Direct positive-definite Gram logarithmic bound from per-column logarithmic prices
`D·log(a(i, y) / d(i, y)) ≤ a_i` for `i < m` and `∑_{i<m} a_i ≤ γ`. -/
theorem symmetric_positive_gram_sum_under (a d aPos aNeg : PTm 2) (H Y m y D : PTm n) (γ : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps (ratioBody a d) (gramMatrix H Y m) m y)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      under (inst2 a (var 0) (Syn.shift y)) (inst2 d (var 0) (Syn.shift y)) (Syn.shift D)
        ⟨inst2 aPos (var 0) (Syn.shift y), inst2 aNeg (var 0) (Syn.shift y)⟩))
    (hγ : Γ ⊢[PRAAx] zle ⟨ap2 (sumF aPos) m y, ap2 (sumF aNeg) m y⟩ γ) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  have hd : Γ ⊢[PRAAx] positiveDens d m y := by
    refine .allI (.impI ?_)
    exact (hAll.allOpen.wk.impE Prf.hyp0).andE₁.andE₂
  exact symmetric_positive_gram_under a d H Y m y D
    ⟨ap2 (sumF aPos) m y, ap2 (sumF aNeg) m y⟩ γ hD hSym hPos hY hd hCaps
    (under_natProd a d aPos aNeg m y D hD hAll) hγ

/-- Certified logarithmic size bound for `Q = det(Yᵀ (Lᵀ D₀ L) Y)` directly from per-column
logarithmic prices `D·log(a(i, y) / d(i, y)) ≤ a_i` for `i < m`. -/
theorem certified_column_sum_under (w a d aPos aNeg : PTm 2) (L Y m x y D : PTm n) (γ : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed (matrix L m m) Y m m) m m x y)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      under (inst2 a (var 0) (Syn.shift y)) (inst2 d (var 0) (Syn.shift y)) (Syn.shift D)
        ⟨inst2 aPos (var 0) (Syn.shift y), inst2 aNeg (var 0) (Syn.shift y)⟩))
    (hγ : Γ ⊢[PRAAx] zle ⟨ap2 (sumF aPos) m y, ap2 (sumF aNeg) m y⟩ γ) :
    let Q := determinant (gramMatrix (certified w L m x) Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  have hd : Γ ⊢[PRAAx] positiveDens d m y := by
    refine .allI (.impI ?_)
    exact (hAll.allOpen.wk.impE Prf.hyp0).andE₁.andE₂
  exact certified_column_under w a d L Y m x y D
    ⟨ap2 (sumF aPos) m y, ap2 (sumF aNeg) m y⟩ γ hm hD pos hL hY hd hCaps
    (under_natProd a d aPos aNeg m y D hD hAll) hγ

/-- Factored logarithmic size bound for `Q = det(Yᵀ H Y)` with cellwise certificate
`H = Lᵀ D₀ L` directly from per-column logarithmic prices `D·log(a(i, y) / d(i, y)) ≤ a_i`. -/
theorem factored_column_sum_under (w a d aPos aNeg : PTm 2) (H L Y m x y D : PTm n) (γ : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed (matrix L m m) Y m m) m m x y)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      under (inst2 a (var 0) (Syn.shift y)) (inst2 d (var 0) (Syn.shift y)) (Syn.shift D)
        ⟨inst2 aPos (var 0) (Syn.shift y), inst2 aNeg (var 0) (Syn.shift y)⟩))
    (hγ : Γ ⊢[PRAAx] zle ⟨ap2 (sumF aPos) m y, ap2 (sumF aNeg) m y⟩ γ) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  have hd : Γ ⊢[PRAAx] positiveDens d m y := by
    refine .allI (.impI ?_)
    exact (hAll.allOpen.wk.impE Prf.hyp0).andE₁.andE₂
  exact factored_column_under w a d H L Y m x y D
    ⟨ap2 (sumF aPos) m y, ap2 (sumF aNeg) m y⟩ γ hm hD cert pos hL hY hd hCaps
    (under_natProd a d aPos aNeg m y D hD hAll) hγ

end LeanProofs.IPRA.Analysis.RationalGramLogBound
