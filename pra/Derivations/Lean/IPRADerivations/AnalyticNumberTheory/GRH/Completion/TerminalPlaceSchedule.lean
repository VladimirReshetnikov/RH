import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPlacePrice
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.GaussianGammaCanonicalExponent

/-! Pay the finite logarithm reading from the archimedean exponent and
the two signed arithmetic sums. The field degree cancels from the
required inequality. The mesh and factorial horizon can be fixed
after the table and denominator have been chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianPositiveRationalLogarithm (sample source logF)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PolynomialBisection (zle_congr zle_scale zle_add zle_refl)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open RationalValueBounds (upper upper_mono_den upper_congr upper_two_errors_same)
open TerminalPlaceLog (weight support)
open TerminalPlacePrice (mesh budget)
open TerminalSignedHeight (clock reading)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charge (S m : PTm n) (v : ZT n) := ZT.ofNat S*(ZT.ofNat m*(v+ZT.ofNat one))

def balance (T C S D M L : PTm n) (v b : ZT n) :=
  zle (ZT.ofNat D*weight T C M L) (ZT.ofNat (S*fact L)*(b-v-ZT.ofNat one))

theorem multiplier (T C S m D M L : PTm n) (v b : ZT n)
    (h : Γ ⊢[PRAAx] balance T C S D M L v b) :
    Γ ⊢[PRAAx] budget D (fact L) (charge S m v) (ZT.ofNat m*weight T C M L) (ZT.ofNat (m*S)*b) := by
  have a := zle_refl (Γ := Γ) (charge S m v*ZT.ofNat (fact L))
  refine zle_congr ?_ ?_ (zle_add a (zle_scale m h))
  all_goals
    simp only [charge,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_ofNat,Q.mk_mul,map_mul]
    ring

theorem support_of_horizon (T C M L : PTm n) (h : Γ ⊢[PRAAx] le (M*C) L) :
    Γ ⊢[PRAAx] support T C M L := by
  ipra_enter [hi] with [h]
  ipra_scope i sh Δ shifting [C,M,L]
  have n : Δ ⊢[PRAAx] le (i+one) C' := le_congr (by ipra_ring) (.eqRefl _) hi
  exact .impI (.impI (le_trans (mul_le_mul_left M' n) h).wk.wk)

theorem arch_sample (U V S D p M : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le M (unit p))
    (order : Γ ⊢[PRAAx] realOrder logF constantF
      (GaussianPositiveRationalLogarithm.data (pw U S) (pw V S)) (embed (normalize a D))) :
    Γ ⊢[PRAAx] upper (fstT (sample p (pw U S) (pw V S))) (normalize a D) two M := by
  let x := normalize a D
  have read := (congrFst (constant_at (Γ := Γ) p (embed x))).eqTrans
    ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point x
      (RationalNormalForm.normalize_well_formed _ _ hD)))
  exact upper_mono_den (unit_positive p) hp (upper_two_errors_same (unit_positive p)
    (upper_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) (real_order_at _ _ _ _ p p order)))

theorem read (T C S m U V D M L : PTm n) (v b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le (mesh T C m D) M)
    (h : Γ ⊢[PRAAx] support T C M L) (src : Γ ⊢[PRAAx] source U V)
    (order : Γ ⊢[PRAAx] realOrder logF constantF
      (GaussianPositiveRationalLogarithm.data (pw U S) (pw V S)) (embed (normalize (charge S m v) D)))
    (finite : Γ ⊢[PRAAx] balance T C S D M L v b) :
    Γ ⊢[PRAAx] reading T C S m U V D (binaryLength M) b := by
  have hp : Γ ⊢[PRAAx] le M (unit (clock D (binaryLength M))) :=
    le_trans (binary_length_correct M).andE₁ (unit_monotone (le_add_left _ _))
  exact TerminalPlacePrice.read T C S m U V D M L _ _ b hD hM hp h src
    (arch_sample U V S D _ M _ hD hp order) (multiplier T C S m D M L v b finite)

#print axioms multiplier
#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceSchedule
