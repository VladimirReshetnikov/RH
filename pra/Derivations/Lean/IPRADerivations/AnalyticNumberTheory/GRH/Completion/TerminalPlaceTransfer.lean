import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalOrbitCeiling

/-! Transfer a price from an earlier harmonic mesh to the adaptive
mesh of the norm. The earlier factorial horizon need only cover the
nonzero prime rows. Compare at one common sample of the same ratio
to make the cost depend on the exponents and not on the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit)
open GaussianNamedPositiveExponentialOrder (scalar_coordinate_distance)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PolynomialBisection (zle_scale zle_scale_cancel)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalValueBounds (upper upper_congr upper_of_radius upper_mono upper_triangle_same)
open TerminalPlaceLog (weight total support)
open TerminalPlaceReading (error read)
open TerminalPlaceSchedule (balance support_of_horizon)
open TerminalPlacePrice (mesh)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def debit (T C D : PTm n) := error T C one*D

private theorem coordinate (q r A M B D : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] distanceBounded q r A M) (paid : Γ ⊢[PRAAx] le (A*D) (B*M)) :
    Γ ⊢[PRAAx] upper (fstT q) (fstT r) B D :=
  upper_mono _ _ _ _ _ _ hM (upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hM h)) paid

private theorem first (x : ZT n) (L : PTm n) :
    Γ ⊢[PRAAx] fstT (embed (normalize x (fact L))) ≐ normalize x (fact L) :=
  (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
    (RationalNormalForm.normalize_well_formed _ _ (factorial_positive L)))

theorem compare (T C M L N K D A B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le one M) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] support T C M L) (g : Γ ⊢[PRAAx] support T C N K)
    (ha : Γ ⊢[PRAAx] le (debit T C D) (A*M)) (hb : Γ ⊢[PRAAx] le (debit T C D) (B*N)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (D*fact K)*weight T C M L)
      (ZT.ofNat (D*fact L)*weight T C N K + ZT.ofNat ((A+B)*fact L*fact K)) := by
  let p := binaryLength (M+N)
  have hp : Γ ⊢[PRAAx] le (M+N) (unit p) := (binary_length_correct _).andE₁
  have left := (read T C one M L p hM (le_trans (le_add_right _ _) hp) h).andE₂
  have right := (read T C one N K p hN (le_trans (le_add_left _ _) hp) g).andE₂
  have u := upper_triangle_same hD (coordinate _ _ _ _ _ _ hM (distance_symmetric _ _ _ _ hM left) ha)
    (coordinate _ _ _ _ _ _ hN right hb)
  have s := RationalRepresentedUpper.to_signed _ _ _ _ _ _ _ _
    (normalize_preserves_value _ _ (factorial_positive L))
    (normalize_preserves_value _ _ (factorial_positive K))
    (upper_congr (first _ L) (first _ K) (.eqRefl _) (.eqRefl _) u)
  unfold RationalRepresentedUpper.left RationalRepresentedUpper.right at s
  ipra_zle zsl s

def prior (T C S D N K E : PTm n) (v b : ZT n) :=
  zle (ZT.ofNat D*weight T C N K + ZT.ofNat ((one+E)*fact K))
    (ZT.ofNat (S*fact K)*(b-v-ZT.ofNat one))

theorem transfer (T C S D m N K E : PTm n) (v b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (hN : Γ ⊢[PRAAx] le one N) (g : Γ ⊢[PRAAx] support T C N K)
    (he : Γ ⊢[PRAAx] le (debit T C D) (E*N)) (price : Γ ⊢[PRAAx] prior T C S D N K E v b) :
    let M := mesh T C m D
    Γ ⊢[PRAAx] balance T C S D M (M*C) v b := by
  intro M
  have hM : Γ ⊢[PRAAx] le one M := by ipra_pos using [M,mesh]
  have ha : Γ ⊢[PRAAx] le (debit T C D) (one*M) := by
    unfold debit error M mesh
    ipra_le!
  have s := compare T C M (M*C) N K D one E hD hM hN
    (support_of_horizon _ _ _ _ (le_refl _)) g ha he
  have t := zle_scale (fact (M*C)) price
  apply zle_scale_cancel (factorial_positive K)
  ipra_zle zsl s + zsl t

#print axioms compare
#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceTransfer

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling.Data

open_ipra
open TerminalPlaceLog (support)
open TerminalPlaceTransfer (debit prior)

variable {Γ : List (Fm PTm 1)}

theorem price_of_prior (z : Data) (N K E : PTm 1) (b : ZT 1)
    (guards : Γ ⊢[PRAAx] z.guards) (hN : Γ ⊢[PRAAx] le one N)
    (rows : Γ ⊢[PRAAx] support z.caps z.cutoff N K)
    (paid : Γ ⊢[PRAAx] le (debit z.caps z.cutoff z.denominator) (E*N))
    (price : Γ ⊢[PRAAx] prior z.caps z.cutoff z.power z.denominator N K E z.exponent b) :
    Γ ⊢[PRAAx] z.price b :=
  TerminalPlaceTransfer.transfer _ _ _ _ _ _ _ _ _ _ guards.andE₂.andE₂ guards.andE₁ hN rows paid price

#print axioms price_of_prior

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling.Data
