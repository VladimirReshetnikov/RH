import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTraceClasses

/-! # A single trace radius for the full frame and its adjoint

For f = φ(P) and C = 6Pd(fU)², the radius is 2C²·fC. The unit cube
in dimension U·2f costs the dimension times the trace of the repeated
metric. The two energy bounds contribute another U², so both sides
contain U⁴. The comparison also holds at rank zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceHeight (P d U : PTm n) := PTm.num 6*(P*d)*(phi P*U*(phi P*U))

def traceEnergy (P d U : PTm n) :=
  let C := traceHeight P d U
  two*(C*C)

ipra_subst traceHeight [phi]
ipra_subst traceEnergy [subst_traceHeight]

private theorem cube_factor (P d U c f : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le c d) (hf : Γ ⊢[PRAAx] le one f) :
    let C := PTm.num 6*(P*d)*(f*U*(f*U))
    let h := two*f
    let w := f*f*(two+two*c)
    Γ ⊢[PRAAx] le (U*U*((U*h)*(U*w))) (f*C*(f*C)) := by
  intro C h w
  have pos : Γ ⊢[PRAAx] le one (f*f*f*(P*P*d)) := by
    ipra_pos with [hf,hp,le_trans hc hd]
  have small : Γ ⊢[PRAAx] le (two+two*c) (PTm.num 18*(f*f*f*(P*P*d))*d) := by
    ipra_le 2*sl hc + 4*sl hd + 𝔞 (PTm.num 14*d) + 𝔞 (PTm.num 18*d)*sl pos
  exact le_congr (by unfold h w; ipra_ring) (by unfold C; ipra_ring)
    (mul_le_mul_left (U*U*(U*U)*two*f*f*f) small)

private theorem radius_square (f C : PTm n) :
    let E := two*(C*C)
    let b := two*f*pw C (PTm.num 3)
    Γ ⊢[PRAAx] E*E*(f*C*(f*C)) ≐ b*b := by
  dsimp only
  ipra_pow_eq

theorem energy_radius (P d U c : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le c d) :
    let f := phi P
    let h := two*f
    let w := f*f*(two+two*c)
    let E := U*traceEnergy P d U
    let b := traceRadius P d U
    Γ ⊢[PRAAx] le (E*(E*((U*h)*(U*w)))) (b*b) := by
  intro f h w E b
  let e := traceEnergy P d U
  have cube := cube_factor P d U c f hp hc hd (AnalyticNumberTheory.Order.phi_positive hp)
  exact le_congr (by unfold E e h w; ipra_ring) (radius_square f (traceHeight P d U))
    (mul_le_mul_left (e*e) cube)

#print axioms subst_traceHeight
#print axioms subst_traceEnergy
#print axioms energy_radius

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
