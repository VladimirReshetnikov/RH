import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueWeight

/-! Integer analogue of the additive-character estimate for two
orbits. If both stabilizer masses are at most H and R² bounds the
size of the ambient space, q times the mass of the zero pairings
is at most the total mass plus (q−1)RH. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit

open_ipra
open SpreadResidueGram (gain loss)
open SpreadResidueReindex (translations)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fixed (w X : PTm 2) : PTm 2 :=
  stabilizes X (var 0) (sndT (var 1))*inst2 w (var 0) (fstT (var 1))

def vanishes (w D X Y : PTm 2) : PTm 2 :=
  eqb zero (evaluate D X Y (var 0) (sndT (var 1)))*inst2 w (var 0) (fstT (var 1))

def mass (w X : PTm 2) (G u y : PTm n) := ap2 (sumF (fixed w X)) G (pairT u y)

def hits (w D X Y : PTm 2) (G u y : PTm n) := ap2 (sumF (vanishes w D X Y)) G (pairT u y)

ipra_subst mass
ipra_subst hits

theorem fixed_at (w X : PTm 2) (s u y : PTm n) :
    Γ ⊢[PRAAx] inst2 (fixed w X) s (pairT u y) ≐ stabilizes X s y*inst2 w s u := by
  ipra_eval [fixed,subst_stabilizes]
  exact congrMul (.eqRefl _) (congrInst2 w (.eqRefl _) (fst_pair u y))

theorem vanishes_at (w D X Y : PTm 2) (s u y : PTm n) :
    Γ ⊢[PRAAx] inst2 (vanishes w D X Y) s (pairT u y) ≐
      eqb zero (evaluate D X Y s y)*inst2 w s u := by
  ipra_eval [vanishes,subst_evaluate]
  exact congrMul (.eqRefl _) (congrInst2 w (.eqRefl _) (fst_pair u y))

theorem sum_credit (w X Y : PTm 2) (G N q R u y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (credits w X Y)) G (data N q R u y) ≐
      q*(pred q*(R*R*mass w X G u y+N*mass w Y G u y))+q*(R+R)*ap2 (sumF w) G u := by
  unfold mass
  ipra_sum_lin on G [_hs] using [subst_data]
  ipra_rw [credit_at w X Y _ _ _ _ _ _,fixed_at w X _ _ _,fixed_at w Y _ _ _]
    using [subst_credit,subst_data,subst_stabilizes]
  unfold credit gain
  ipra_ring

theorem sum_debit (w D X Y : PTm 2) (G N q R u y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (debits w D X Y)) G (data N q R u y) ≐
      q*(q*R)*hits w D X Y G u y := by
  unfold hits
  ipra_sum_lin on G [_hs] using [subst_data]
  ipra_rw [debit_at w D X Y _ _ _ _ _ _,vanishes_at w D X Y _ _ _]
    using [subst_debit,subst_data,subst_evaluate]
  unfold debit loss
  ipra_ring

private theorem bound (q R N A B H Z T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hR : Γ ⊢[PRAAx] le one R)
    (hN : Γ ⊢[PRAAx] le N (R*R)) (hA : Γ ⊢[PRAAx] le A H) (hB : Γ ⊢[PRAAx] le B H)
    (e : Γ ⊢[PRAAx] le (q*(q*R)*Z+q*(q*R)*Z)
      (q*(pred q*(R*R*A+N*B))+q*(R+R)*T)) :
    Γ ⊢[PRAAx] le (q*Z) (T+pred q*R*H) := by
  apply Common.mul_cancel_le (Common.one_le_mul q (R+R) hq (by ipra_le! with [hR]))
  have r := Common.mul_le_mul hN hB
  ipra_le sl e + 𝔞 q * 𝔞 (pred q) * (𝔞 R * 𝔞 R * sl hA + sl r)

theorem zero_mass (V : ZB3) (p inv w D X Y : PTm 2) (G N q R L x u y H : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hR : Γ ⊢[PRAAx] le one R) (hN : Γ ⊢[PRAAx] le N (R*R))
    (perm : Γ ⊢[PRAAx] translations p inv G u)
    (a : Γ ⊢[PRAAx] certified V p w D X Y G N q L x u y)
    (sx : Γ ⊢[PRAAx] le (mass w X G u y) H) (sy : Γ ⊢[PRAAx] le (mass w Y G u y) H) :
    Γ ⊢[PRAAx] le (q*hits w D X Y G u y) (ap2 (sumF w) G u+pred q*R*H) := by
  have e := positive V p inv w D X Y G N q R L x u y hG hq hL perm a
  have d := sum_debit (Γ := Γ) w D X Y G N q R u y
  exact bound _ _ _ _ _ _ _ _ hq hR hN sx sy
    (le_congr (congrAdd d d) (sum_credit _ _ _ _ _ _ _ _ _) e)

#print axioms zero_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit
