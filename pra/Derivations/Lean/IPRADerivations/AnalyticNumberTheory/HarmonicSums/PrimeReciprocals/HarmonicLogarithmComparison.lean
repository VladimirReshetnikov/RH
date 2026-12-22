import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.HarmonicLogarithmProduct
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.DyadicCutoffBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmOrder
import IPRADerivations.Analysis.Names.Arithmetic.RationalGaussianNameEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalUpperRepresentation
import IPRADerivations.Core.IntCertificates

/-! # From an integer product inequality to a weighted logarithm sum

All logarithms use the same harmonic mesh. Only the individual bases
need to fit its horizon. Neither the product nor its powers need fit. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHarmonicProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GammaEulerMesh (factorial_positive)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianNaturalFraction (radius_embedding)
open GaussianPositiveRationalLogarithmOrder (interval_order)
open GaussianRationalDistanceOrder (distance_congr)
open PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds)
open PrimeRemainderHarmonicBound (logNum)
open RationalGaussianNameEmbedding (distance_iff_radius)
open RationalHarmonicInterval (interval horizon)
open RationalValueBounds (upper_of_radius radius_symmetric upper_order_right upper_triangle_same)
open TerminalHarmonicRow (close covered initial step weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- If two products are ordered, so are their logarithm sums up to
the combined mass error. Both sums have the same denominator. -/
theorem compare_sums {M L P Q A B E G : PTm n}
    (hM : Γ ⊢[PRAAx] le one M)
    (p : Γ ⊢[PRAAx] close M L P A E)
    (q : Γ ⊢[PRAAx] close M L Q B G)
    (ord : Γ ⊢[PRAAx] le P Q) :
    Γ ⊢[PRAAx] le (M*A) (M*B+(num 4*E+num 4*G)*fact L) := by
  let F := fact L
  let C := num 4*E+num 4*G
  have hf : Γ ⊢[PRAAx] le one F := factorial_positive L
  have hp := (distance_iff_radius (interval P one M) (fraction A F) _ _ hM).iffMp
    (distance_congr (.eqRefl _) (radius_embedding A F hf).eqSymm (.eqRefl _) (.eqRefl _) p.andE₂)
  have hq := (distance_iff_radius (interval Q one M) (fraction B F) _ _ hM).iffMp
    (distance_congr (.eqRefl _) (radius_embedding B F hf).eqSymm (.eqRefl _) (.eqRefl _) q.andE₂)
  have upper := upper_triangle_same hM
    (upper_order_right _ _ _ _ _ (upper_of_radius _ _ _ _ (radius_symmetric _ _ _ _ hp))
      (interval_order P Q one M ord)) (upper_of_radius _ _ _ _ hq)
  have cross := RationalUpperRepresentation.upper_from_representations _ _ F F C M
    (ZT.ofNat A) (ZT.ofNat B) (fraction_represents _ _ hf) (fraction_represents _ _ hf) upper
  have bound : Γ ⊢[PRAAx] zle (ZT.ofNat (F*(M*A))) (ZT.ofNat (F*(M*B+C*F))) := by
    ipra_zle zsl cross
  exact Common.mul_cancel_le hf (le_congr (add_zero _) (add_zero _) bound)

/-- Price an extra power of two at one logarithm unit per copy.
The two endpoint powers and the extra power may have arbitrary exponents. -/
theorem sum_of_powers {M L P S E : PTm n} (X Y D τ : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hx : Γ ⊢[PRAAx] le one X) (xy : Γ ⊢[PRAAx] le X Y) (hy : Γ ⊢[PRAAx] le two Y)
    (room : Γ ⊢[PRAAx] le (M*succ Y) L)
    (price : Γ ⊢[PRAAx] close M L P S E)
    (order : Γ ⊢[PRAAx] le (pw Y D) (P*pw X D*pw two τ)) :
    let F := fact L
    Γ ⊢[PRAAx] le (M*(D*logNum M F Y))
      (M*(D*logNum M F X+S+τ*F)+(num 8*D+num 8*τ+num 8*E+num 8)*F) := by
  intro F
  have cover (u v : PTm n) (pos : Γ ⊢[PRAAx] le one u) (small : Γ ⊢[PRAAx] le u Y) :
      Γ ⊢[PRAAx] covered M L u v := by
    have fit : Γ ⊢[PRAAx] le (horizon u one M) L :=
      le_trans (mul_le_mul_left M (by ipra_le sl small)) room
    exact .impI (.andI pos.wk fit.wk)
  have left := step M L one zero zero Y D hM (initial M L hM) (cover Y D (le_trans hx xy) (le_refl Y))
  have part := step M L P S E X D hM price (cover X D hx xy)
  have right := step M L _ _ _ two τ hM part (cover two τ Common.one_le_two hy)
  have raw := compare_sums hM left right (le_congr (one_mul _).eqSymm (.eqRefl _) order)
  have twoLog := (cutoff_log_dyadic_bounds M F two one one hM
    (le_congr (pw_one two).eqSymm (.eqRefl _) (le_refl _))
    (le_congr (.eqRefl _) (pw_one two).eqSymm (le_refl _))).andE₂
  ipra_le [weight,F] sl raw + 𝔞 (M*τ)*sl twoLog + 𝔞 (fact L)*(4*𝔞 τ+4*𝔞 E+8)

#print axioms compare_sums
#print axioms sum_of_powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHarmonicProduct
