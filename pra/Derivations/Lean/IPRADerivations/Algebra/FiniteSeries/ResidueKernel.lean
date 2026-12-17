import IPRADerivations.Algebra.FiniteSeries.ScalarDivision
import IPRADerivations.Algebra.FiniteSeries.EvaluationKernel
import IPRADerivations.Algebra.FiniteSeries.ResidueInclusion
import IPRADerivations.Algebra.FiniteSeries.MonicEvaluation
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteAlgebra.ExactDivision
import IPRADerivations.Algebra.FiniteAlgebra.ResidueZeroFold
import IPRADerivations.Foundations.CrtCoprime

/-! # The kernel of a residue map of a monic packet

Let `𝒜 = (ℤ/q)[Y]/(…)` be a monic packet of degree `F`, let `g` be a monic
scalar polynomial of degree `G ≤ F`, and let `ρ` be a coefficient homomorphism
from `𝒜` to a monic packet `𝔅 = (ℤ/p)[y]/(…)` of degree `G`, with `p ∣ q`,
`ρ(Y) = y` and `g(y) = 0`. For example `𝔅 = (ℤ/p)[y]/(g)`.

`residue_kernel`: every `c` with `ρ(c) = 0` is

  `c = t(Y) · g(Y) + p · h(Y)`

for two explicit sequences of numbers `t` and `h`. So the kernel of `ρ` is the
ideal `(g(Y), p)`, with a computed witness.

The proof divides `c` by `g` as scalar polynomials (`scalar_division`). The
image of the remainder is its own coordinate vector in `𝔅`, because the degree
of `𝔅` is the degree of `g`; so the remainder vanishes modulo `p` coordinate by
coordinate, and `residue_zero_multiple` divides it by `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (quotientVector subst_quotientVector exact_vector_quotient)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts (zero_coordinates_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueZeroFold (packed_zero_coordinates)
open MonicCoefficients (monic_unit_action monic_eval_self)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
theorem packed_eval_length_congr (q J r s X A : PTm n) {a b : PTm n}
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] packedEval q J r s X a A ≐ packedEval q J r s X b A := by
  ipra_rw [h] using [subst_packedEval]

omit [ModularCoefficients] [MonicCoefficients] in
/-- A sequence that vanishes modulo `p` as a vector has, modulo any multiple `q`
of `p`, coordinates divisible by `p`. -/
theorem divisible_of_residue_zero (p q G B i : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (h : Γ ⊢[PRAAx] coeffScale p G one B ≐ coeffZero p G) (hi : Γ ⊢[PRAAx] lt i G) :
    Γ ⊢[PRAAx] dvd p (entry (scalarVector q G one B) i) := by
  have e1 := scalar_vector_at q G one B i hi
  have e2 : Γ ⊢[PRAAx] entry (coeffScale p G one B) i ≐ rem (one * entry B i) p := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact scalar_vector_at p G one B i hi
  have e3 : Γ ⊢[PRAAx] entry (coeffZero p G) i ≐ zero := by
    rw [CoordinateCoefficients.coordinate_zero]
    exact zero_coordinates_at _ _ _ (packed_zero_coordinates p G) hi
  have z : Γ ⊢[PRAAx] rem (one * entry B i) p ≐ zero :=
    e2.eqSymm.eqTrans ((entry_congr h (.eqRefl i)).eqTrans e3)
  exact (congrAp2 remF e1 (.eqRefl p)).eqTrans
    ((remdvd (Common.pos_of_one_le hp) (Common.pos_of_one_le hq) hd).eqTrans z)

/-- If a sequence `B` vanishes modulo `p` below `G`, then `B(X) = p · h(X)` at
every element of every packet whose modulus is a multiple of `p`. -/
theorem residue_zero_multiple (p q F R S X G B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (h : Γ ⊢[PRAAx] coeffScale p G one B ≐ coeffZero p G) :
    Γ ⊢[PRAAx] packedEval q F R S X G B ≐
      coeffScale q F p (packedEval q F R S X G (quotientVector p G (scalarVector q G one B))) := by
  have norm : Γ ⊢[PRAAx] scalarVector q G one (scalarVector q G one B) ≐ scalarVector q G one B := by
    have idem := coeff_scale_one_scale q G one B hq
    simp only [CoordinateCoefficients.coordinate_scale] at idem
    exact idem
  have divisible : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift G) ⟶
      dvd (Syn.shift p) (entry (Syn.shift (scalarVector q G one B)) (var 0))) := by
    ipra_enter [hi] with [hp,hq,hd,h] using [subst_scalarVector,subst_coeffScale,subst_coeffZero,subst_entry]
    exact divisible_of_residue_zero _ _ _ _ (var 0) hp hq hd h hi
  have ex := exact_vector_quotient q G p (scalarVector q G one B) hp norm divisible
  refine (monic_eval_reduced q F R S X G B hq).eqSymm.eqTrans ?_
  refine (packed_eval_scalar_vector q F R S X G one B hq).eqSymm.eqTrans ?_
  exact (monic_eval_congr q F R S X G ex.eqSymm).eqTrans
    (packed_eval_scalar_vector q F R S X G p _ hq)

/-- The quotient by `p` of the normalized scalar remainder of `c` by `g`. -/
def residueCofactor (p q S₂ N g G c m : PTm n) :=
  quotientVector p G (scalarVector q G one (scalarRemainder q S₂ N g G c m))

/-- The kernel of a residue map is the ideal `(g(Y), p)`. -/
theorem residue_kernel (f : PTm 2) (p q F R S G r T x S₂ N g m c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] le two G) (hr : Γ ⊢[PRAAx] lt r (pw p G))
    (hFG : Γ ⊢[PRAAx] G + m ≐ F) (size : Γ ⊢[PRAAx] le (succ F) N)
    (hg : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) G)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p G r T x)
    (gen : Γ ⊢[PRAAx] inst2 f (basis q F one) x ≐ basis p G one)
    (nil : Γ ⊢[PRAAx] packedEval p G r T (basis p G one) (succ G) g ≐ coeffZero p G)
    (zero : Γ ⊢[PRAAx] inst2 f c x ≐ coeffZero p G) :
    Γ ⊢[PRAAx] coeffScale q F one c ≐ coeffAdd q F
      (coeffMul q F R S (packedEval q F R S (basis q F one) m (scalarQuotient q S₂ N g G c m))
        (packedEval q F R S (basis q F one) (succ G) g))
      (coeffScale q F p (packedEval q F R S (basis q F one) G (residueCofactor p q S₂ N g G c m))) := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have hG1 := le_trans Common.one_le_two hG
  let Y := basis q F one
  let t := scalarQuotient q S₂ N g G c m
  let ā := scalarRemainder q S₂ N g G c m
  let tY := packedEval q F R S Y m t
  let gY := packedEval q F R S Y (succ G) g
  let rY := packedEval q F R S Y G ā
  have sizeGm : Γ ⊢[PRAAx] le (succ (G + m)) N := le_congr (congrSucc hFG.eqSymm) (.eqRefl N) size
  have div : Γ ⊢[PRAAx] packedEval q F R S Y (G + m) c ≐ coeffAdd q F (coeffMul q F R S tY gY) rY :=
    scalar_division q S₂ F R S Y N g G c m hq hF1 hR hg sizeGm
  have self : Γ ⊢[PRAAx] packedEval q F R S Y (G + m) c ≐ coeffScale q F one c :=
    (packed_eval_length_congr q F R S Y c hFG).eqTrans (monic_eval_self q F R S c hq hF hR)
  -- the image of an evaluation at the generator
  have nat (L B : PTm n) : Γ ⊢[PRAAx] inst2 f (packedEval q F R S Y L B) x ≐
      packedEval p G r T (basis p G one) L B :=
    (coeff_map_packed_eval f q F R S p G r T x Y L B posq posp hom).eqTrans
      (packed_eval_point_congr p G r T L B gen)
  have lhs : Γ ⊢[PRAAx] inst2 f (packedEval q F R S Y (G + m) c) x ≐ coeffZero p G :=
    (congrInst2 f self (.eqRefl x)).eqTrans
      ((coeff_map_scale_of_hom f q F R S p G r T x one c hq hF1 hR hp hG1 hr hom).eqTrans
        ((scalar_right_congr p G one zero).eqTrans (Coefficients.scalar_zero_vec p G one)))
  have rhs : Γ ⊢[PRAAx] inst2 f (coeffAdd q F (coeffMul q F R S tY gY) rY) x ≐ coeffScale p G one ā :=
    (coeff_map_add f q F R S p G r T x _ rY hom).eqTrans
      ((sum_congr p G
          ((coeff_map_mul f q F R S p G r T x tY gY hom).eqTrans
            ((mul_pair_congr p G r T (.eqRefl _) ((nat (succ G) g).eqTrans nil)).eqTrans
              (Coefficients.empty_product p G r T _)))
          ((nat G ā).eqTrans (monic_eval_self p G r T ā hp hG hr))).eqTrans
        (zero_scalar p G one ā posp))
  have resZero : Γ ⊢[PRAAx] coeffScale p G one ā ≐ coeffZero p G :=
    rhs.eqSymm.eqTrans ((congrInst2 f div.eqSymm (.eqRefl x)).eqTrans lhs)
  exact self.eqSymm.eqTrans (div.eqTrans
    (sum_congr q F (.eqRefl _) (residue_zero_multiple p q F R S Y G ā posp posq hd resZero)))

#print axioms residue_zero_multiple
#print axioms residue_kernel

end LeanProofs.IPRA.Algebra.FiniteSeries
