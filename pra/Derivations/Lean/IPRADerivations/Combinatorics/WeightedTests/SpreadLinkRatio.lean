import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkCardinal

/-! The arithmetic of the lower moment ratio. A quarter of a power
of b allows clearing the 15/2 main exponent and its error together.
No division by a measured mass or by a stabilizer size is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For a ratio X/Y and w = k f, this is the lower side of the
multiplicative comparison with M^w times the coordinate and
factorial term Z, with combined loss b^(31 w / 4). -/
def comparison (b M w X Y Z : PTm n) :=
  le (pw (pw M w*Z*Y) (num 4)) (pw b (num 31*w)*pw X (num 4))

ipra_subst comparison

private theorem four (a : PTm n) :
    Γ ⊢[PRAAx] pw a (num 4) ≐ a*a*(a*a) :=
  (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 4 ≐ two+two) (.eqRefl a)).eqTrans
    ((pw_add _ _ _).eqTrans (congrMul (Common.pw_two a) (Common.pw_two a)))

private theorem exponent (b M w : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le (pw b (num 19)) M) :
    Γ ⊢[PRAAx] le (pw b (num 31*w)*pw (pw b (num 11*w)) (num 4)) (pw (pw M w) (num 4)) := by
  refine le_trans ?_ (pw_le_pw _ (pw_le_pw w hm))
  ipra_rw* [pw_pow]
  refine le_congr (pw_add _ _ _) (.eqRefl _) (pw_le_pw_exp hb ?_)
  ipra_le 𝔞 w

theorem lower (b M w X Y Z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le (pw b (num 19)) M)
    (hz : Γ ⊢[PRAAx] le one Z) (e : Γ ⊢[PRAAx] comparison b M w X Y Z) :
    Γ ⊢[PRAAx] le (pw b (num 11*w)*Y) X := by
  have q : Γ ⊢[PRAAx] le (pw M w*Y) (pw M w*Z*Y) := by ipra_le 𝔞 (pw M w)*𝔞 Y*sl hz
  have bound := le_trans (pw_le_pw (num 4) q) e
  have t : Γ ⊢[PRAAx] le (pw (pw b (num 11*w)*Y) (num 4)) (pw X (num 4)) := by
    apply Common.mul_cancel_le (pw_one_le hb (num 31*w))
    refine le_trans ?_ bound
    ipra_rw [pw_mul_bases,pw_mul_bases]
    exact le_congr (mul_assoc _ _ _) (.eqRefl _)
      (mul_le_mul_right _ (exponent b M w hb hm))
  exact Common.le_of_sq_le (Common.le_of_sq_le (le_congr (four _) (four _) t))

theorem cancel (G d L B P H U V Y W : PTm n)
    (hw : Γ ⊢[PRAAx] le one W)
    (bessel : Γ ⊢[PRAAx] le B (H*U))
    (src : Γ ⊢[PRAAx] le (H*V) (d*W))
    (tgt : Γ ⊢[PRAAx] le (L*W) (G*Y))
    (ratio : Γ ⊢[PRAAx] le (P*(U*Y)) V) :
    Γ ⊢[PRAAx] le (P*(B*L)) (G*d) := by
  apply Common.mul_cancel_le hw
  ipra_le 𝔞 P*𝔞 B*sl tgt + 𝔞 P*𝔞 G*𝔞 Y*sl bessel + 𝔞 H*𝔞 G*sl ratio + 𝔞 G*sl src

#print axioms lower
#print axioms cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio
