import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicWeightMesh
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicDyadic
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PsiModulus

/-! # Comparing harmonic logarithms across two meshes

With one mesh covering a power of the base, compare the logarithm of
any smaller argument to that of the base on a second mesh. The two
factorial denominators can be chosen independently. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicMeshPower

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open HarmonicDyadic (harmonicLogNumerator harmonic_log_numerator_mono harmonic_log_numerator_pow_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiplying the difference of two logarithms at an integer
by `V` bounds the total rounding and refinement error by three. -/
theorem integer_log_le (a M M' L L' V : PTm n)
    (ha : Γ ⊢[PRAAx] le one a)
    (hM : Γ ⊢[PRAAx] le one M) (hM' : Γ ⊢[PRAAx] le one M')
    (clock : Γ ⊢[PRAAx] le V M') (fac : Γ ⊢[PRAAx] le (a*M*V) (fact L))
    (fac' : Γ ⊢[PRAAx] le (a*M'*V) (fact L')) :
    let F := fact L
    let F' := fact L'
    Γ ⊢[PRAAx] le ((V*F')*harmonicLogNumerator M a F) ((V*F)*harmonicLogNumerator M' a F'+num 3*(F*F')) := by
  intro F F'
  let H := L+L'+M*(M'*a)
  have logs := HarmonicWeightMesh.weight_close_one M M' L L' a H hM hM' ha
    (by ipra_le! using [H]) (by ipra_le! using [H]) (by ipra_le! using [H]) (by ipra_le! using [H])
  change Γ ⊢[PRAAx] le (M'*(harmonicLogNumerator M a F*F'))
    (M'*(harmonicLogNumerator M' a F'*F)+M'*M'*a*F+F*F'+M*M'*F') at logs
  have h₁ := mul_le_mul_right (M'*F) fac'
  have h₂ := mul_le_mul_right (F*F') clock
  have mV : Γ ⊢[PRAAx] le (M*V) F :=
    le_trans (le_congr (one_mul _) (by ipra_ring) (mul_le_mul_right (M*V) ha)) fac
  have h₃ := mul_le_mul_right (M'*F') mV
  apply Common.mul_cancel_le (c := M') hM'
  ipra_le 𝔞 V*sl logs + sl h₁ + sl h₂ + sl h₃

/-- If the base logarithm on the second mesh is at least four,
doubling the exponent covers both the mesh error and the error
in the harmonic logarithm of a power on the first mesh. -/
theorem power_log_le (b p k M L B L₀ : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le one k)
    (hM : Γ ⊢[PRAAx] le one M) (hB : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] le p (pw b k)) (paid : Γ ⊢[PRAAx] le (M*pw b k) L)
    (base : Γ ⊢[PRAAx] le (B*b) (fact L₀))
    (large : Γ ⊢[PRAAx] le (num 4*fact L₀) (harmonicLogNumerator B b (fact L₀))) :
    let F := fact L
    let F₀ := fact L₀
    Γ ⊢[PRAAx] le (F₀*harmonicLogNumerator M p F) (two*k*F*harmonicLogNumerator B b F₀) := by
  intro F F₀
  have move := le_trans (le_trans (mul_le_mul_left M (le_base_pw hk)) paid) (PsiModulus.le_fact L)
  have dist := integer_log_le b M B L L₀ one hb hM hB hB
    (le_congr (by ipra_ring) (.eqRefl _) move) (le_congr (by ipra_ring) (.eqRefl _) base)
  have step : Γ ⊢[PRAAx] le (quo F M) F := Division.quo_le_self (Common.pos_of_one_le hM)
  have mesh : Γ ⊢[PRAAx] le (F₀*(harmonicLogNumerator M b F+quo F M))
      (two*F*harmonicLogNumerator B b F₀) := by
    ipra_le sl dist + 𝔞 F₀*sl step + 𝔞 F*sl large
  have pLog := le_trans (harmonic_log_numerator_mono cap)
    (harmonic_log_numerator_pow_bounds hM hb paid).andE₂
  ipra_le 𝔞 F₀*sl pLog + 𝔞 k*sl mesh

#print axioms integer_log_le
#print axioms power_log_le

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicMeshPower
