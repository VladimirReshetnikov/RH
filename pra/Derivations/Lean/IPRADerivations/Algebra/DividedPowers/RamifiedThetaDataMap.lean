import IPRADerivations.Algebra.DividedPowers.RamifiedThetaData
import IPRADerivations.Algebra.DividedPowers.CurveThetaPrecision
import IPRADerivations.Algebra.DividedPowers.MarkedBalance

/-! # A ramified theta certificate at a lower precision and a shorter length

`RamifiedThetaData c a p ρ α m P e A` collects, in the ring of divided-power
tables of the context `c`: the normalization `P(0) = 1`, the square
`α² = −p`, a factor `ρ` of the speed `α`, the correction `e = −4ρA`, the
theta test of the curve with parameter `a` at the speed `α`, and a factor `ρ`
of the evaluation of `P'` at the `x` column.

Every clause is an identity of the table ring or a statement about one entry,
so the certificate is carried by ring homomorphisms of table rings:

* `ramified_theta_data_restrict`: to every shorter table, same packet;
* `ramified_theta_data_map`: along a coefficient homomorphism whose target
  modulus divides the source modulus, at the same length; the parameters are
  replaced by their images and the prime `p` and the degree `m` are unchanged;
* `ramified_theta_data_map_shorter`: both at once.

The theta test in the certificate has the constant `0` in its history; its
image has the constant `f(0)`, which is rewritten to `0` by
`curve_theta_constant_congr`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The theta test depends on the constant of its history only up to derivable equality. -/
theorem curve_theta_constant_congr (c : TableContext Γ) {β β' : PTm n}
    (hβ : Γ ⊢[PRAAx] β ≐ β') (a z k m P : PTm n) (e : Carrier c)
    (h : curveThetaTest c a β z k m P e) : curveThetaTest c a β' z k m P e := by
  have hX : Γ ⊢[PRAAx] sequence readX (succ c.N) (curveHistory c.q c.F c.R c.S a β c.N) ≐
      sequence readX (succ c.N) (curveHistory c.q c.F c.R c.S a β' c.N) := by
    ipra_rw [hβ] using [subst_sequence,subst_curveHistory]
  have tA : ofTable c (jetConst c.q c.F (succ c.N) β) = ofTable c (jetConst c.q c.F (succ c.N) β') :=
    of_table_congr c (by ipra_rw [hβ] using [subst_jetConst])
  have tX := of_table_congr c hX
  have tD := of_table_congr c (jet_rescale_congr c.q c.F c.R c.S (succ c.N) (.eqRefl z) hX)
  have tE : ∀ d Q : PTm n, ofTable c (evalTable c.q c.F c.R c.S d (succ c.N)
      (sequence readX (succ c.N) (curveHistory c.q c.F c.R c.S a β c.N)) Q) =
      ofTable c (evalTable c.q c.F c.R c.S d (succ c.N)
        (sequence readX (succ c.N) (curveHistory c.q c.F c.R c.S a β' c.N)) Q) := fun d Q =>
    of_table_congr c (eval_table_congr _ _ _ _ _ _ hX (.eqRefl Q))
  simp only [curveThetaTest, thetaPolynomialTest] at h ⊢
  simp only [tA, tX, tD, tE] at h
  exact h

/-- A ramified theta certificate restricts to every shorter table. -/
theorem ramified_theta_data_restrict (c : TableContext Γ) (i : PTm n)
    (hi : Γ ⊢[PRAAx] le i c.N) {a p ρ α m P e A : PTm n}
    (h : RamifiedThetaData c a p ρ α m P e A) :
    RamifiedThetaData (atLength c i) a p ρ α m P e A := by
  have rc : ∀ u : PTm n, restrict c i hi (constantTable c u) = constantTable (atLength c i) u :=
    fun u => restrict_constant c i hi u
  refine ⟨h.initial, ?_, ?_, ?_, ?_, ?_⟩
  · have key := congrArg (restrict c i hi) h.square
    simp only [map_pow, map_neg, tableScalar, rc] at key
    exact key
  · obtain ⟨M, hM⟩ := h.factor
    refine ⟨restrict c i hi M, ?_⟩
    have key := congrArg (restrict c i hi) hM
    simp only [map_mul, rc] at key
    exact key
  · have key := congrArg (restrict c i hi) h.correction
    simp only [map_neg, map_mul, map_ofNat, rc] at key
    exact key
  · have t := curve_theta_restrict c i hi a (coeffZero c.q c.F) α p m P _ h.test
    rw [rc] at t
    exact t
  · have d := h.derivative
    dsimp only at d
    obtain ⟨U, hU⟩ := d
    intro H x dP B
    refine ⟨restrict c i hi U, ?_⟩
    have key := congrArg (restrict c i hi) hU
    rw [map_mul, rc, restrict_table] at key
    exact (of_table_curve_eval_long c i hi a (coeffZero c.q c.F) (succ m) _).symm.trans key

variable [UnitalCoefficients]

/-- A ramified theta certificate is carried by a coefficient homomorphism whose target modulus
divides the source modulus, at the same table length. -/
theorem ramified_theta_data_map (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (dv : Γ ⊢[PRAAx] dvd b.q c.q) {a p ρ α m P e A : PTm n}
    (h : RamifiedThetaData c a p ρ α m P e A) :
    RamifiedThetaData (atLength b c.N) (inst2 f a x) p (inst2 f ρ x) (inst2 f α x) m
      (jetMap f (succ (succ (succ m))) x P) (inst2 f e x) (inst2 f A x) := by
  have posc := table_modulus_pos c
  have posb := table_modulus_pos b
  have hpred := pred_rem_of_dvd b.q c.q posb posc dv
  have φc : ∀ u : PTm n, coefficientMap c (atLength b c.N) f x hom (le_refl c.N) (constantTable c u) =
      constantTable (atLength b c.N) (inst2 f u x) := fun u =>
    coefficientMap_constant c (atLength b c.N) f x hom (le_refl c.N) u
  have sc : constantTable (atLength b c.N)
      (inst2 f (coeffScale c.q c.F p (coeffUnit c.q c.F c.R c.S)) x) =
      constantTable (atLength b c.N) (coeffScale b.q b.F p (coeffUnit b.q b.F b.R b.S)) :=
    constant_table_congr (atLength b c.N)
      ((coeff_map_scale_of_hom f _ _ _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR b.hq b.hF b.hR hom).eqTrans
        (scalar_right_congr _ _ _ hom.andE₂.andE₁))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (jet_map_at f _ _ _ _ (Common.lt_succ_of_le (zero_le _))).eqTrans
      ((congrInst2 f h.initial (.eqRefl x)).eqTrans hom.andE₂.andE₁)
  · have key := congrArg (coefficientMap c (atLength b c.N) f x hom (le_refl c.N)) h.square
    simp only [map_pow, map_neg, tableScalar, φc, sc] at key
    exact key
  · obtain ⟨M, hM⟩ := h.factor
    refine ⟨coefficientMap c (atLength b c.N) f x hom (le_refl c.N) M, ?_⟩
    have key := congrArg (coefficientMap c (atLength b c.N) f x hom (le_refl c.N)) hM
    simp only [map_mul, φc] at key
    exact key
  · have key := congrArg (coefficientMap c (atLength b c.N) f x hom (le_refl c.N)) h.correction
    simp only [map_neg, map_mul, map_ofNat, φc] at key
    exact key
  · have t := curve_theta_map c b f x hom hpred a (coeffZero c.q c.F) α p m P _ h.test
    rw [φc] at t
    exact curve_theta_constant_congr (atLength b c.N) hom.andE₁ _ _ _ _ _ _ t
  · have d := h.derivative
    dsimp only at d
    obtain ⟨U, hU⟩ := d
    intro H' x' dP' B'
    refine ⟨coefficientMap c (atLength b c.N) f x hom (le_refl c.N) U, ?_⟩
    have key := congrArg (coefficientMap c (atLength b c.N) f x hom (le_refl c.N)) hU
    rw [map_mul, φc] at key
    have eX : Γ ⊢[PRAAx] jetMap f (succ c.N) x
        (sequence readX (succ c.N) (curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N)) ≐
        sequence readX (succ c.N)
          (curveHistory b.q b.F b.R b.S (inst2 f a x) (coeffZero b.q b.F) c.N) :=
      (jet_map_curve_pair_modulus f c.q b.q c.F c.R c.S b.F b.R b.S x a (coeffZero c.q c.F)
        (coeffZero b.q b.F) c.N c.hq b.hq hpred c.hF c.hR b.hF b.hR hom).andE₁
    have d1 : Γ ⊢[PRAAx] jetMap f (succ (succ m)) x (polyDerivative c.q c.F (succ (succ m)) P) ≐
        polyDerivative b.q b.F (succ (succ m)) (jetMap f (succ (succ (succ m))) x P) :=
      jet_map_poly_derivative f _ _ _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR b.hq b.hF b.hR hom
    have img := (coefficientMap_table_long c (atLength b c.N) f x hom (le_refl c.N) (succ c.N) _
      (le_of_lt (Common.lt_succ_of_le (le_refl c.N)))).trans (of_table_congr (atLength b c.N)
        ((jet_map_eval_table f _ _ _ _ _ _ _ _ _ _ _ _ _ posc posb hom).eqTrans
          (eval_table_congr _ _ _ _ _ _ eX d1)))
    exact img.symm.trans key

/-- A ramified theta certificate at a lower precision and a shorter length. -/
theorem ramified_theta_data_map_shorter (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (dv : Γ ⊢[PRAAx] dvd b.q c.q) (i : PTm n) (hi : Γ ⊢[PRAAx] le i c.N)
    {a p ρ α m P e A : PTm n} (h : RamifiedThetaData c a p ρ α m P e A) :
    RamifiedThetaData (atLength b i) (inst2 f a x) p (inst2 f ρ x) (inst2 f α x) m
      (jetMap f (succ (succ (succ m))) x P) (inst2 f e x) (inst2 f A x) :=
  ramified_theta_data_restrict (atLength b c.N) i hi (ramified_theta_data_map c b f x hom dv h)

#print axioms curve_theta_constant_congr
#print axioms ramified_theta_data_restrict
#print axioms ramified_theta_data_map
#print axioms ramified_theta_data_map_shorter

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
