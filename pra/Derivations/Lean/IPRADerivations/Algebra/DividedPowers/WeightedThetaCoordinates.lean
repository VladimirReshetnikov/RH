import IPRADerivations.Algebra.DividedPowers.CurveThetaCoordinates
import IPRADerivations.Algebra.DividedPowers.WeightedEvaluation

/-! # The two theta coordinates after multiplicative weighting

The four polynomial evaluations use term counts m+3 through m.
This includes a possibly empty last sum when the denominator
polynomial has degree at most two. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open Coefficients TableRing ThetaCoordinates

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem weighted_theta_coordinates (f : PTm 2) (t a z k m P e w : PTm n)
    (hf : Γ ⊢[PRAAx] inst2 f zero t ≐ one)
    (hm : Γ ⊢[PRAAx] weightsMultiplicative f c.q c.F c.R c.S (succ c.N) t)
    (inv : let b := atLength c (succ c.N)
           constantTable b w * constantTable b z = 1)
    (test : let C := atLength c (succ (succ c.N))
            curveThetaTest C a (coeffZero c.q c.F) z k m P (constantTable C e)) :
    let N := succ c.N
    let H := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
    let W := jetWeights f c.q c.F N t
    let x := W (sequence readX N H)
    let y := W (sequence readY N H)
    let j := ofJet (atLength c N)
    let K v := j (jetConst c.q c.F N v)
    let Z v := j (jetRescale c.q c.F c.R c.S N z v)
    let E i Q := j (taylorAt jetEntry c.q c.F c.R c.S N i x Q)
    let dP := polyDerivative c.q c.F (succ (succ m)) P
    let ddP := polyDerivative c.q c.F (succ m) dP
    cleared (K a) (K (coeffScalar c.q c.F c.R c.S k)) (K e) (K w)
      (j x) (j y) (Z x) (Z y)
      (E (succ (succ (succ m))) P) (E (succ (succ m)) dP) (E (succ m) ddP)
      (E m (polyDerivative c.q c.F m ddP)) := by
  intro N H W x y j K Z E dP ddP
  let b := atLength c N
  let u := sequence readX N H
  let v := sequence readY N H
  let g := weightHom b f t hf (weights_mul hm)
  have key := map_cleared g (curve_theta_coordinates c a z k m P e w inv test)
  have const (A : PTm n) : g (constantTable b A) = K A := weight_map_const b f t A hf
  have scale (A : PTm n) :
      g (ofTable b (jetRescale c.q c.F c.R c.S N z A)) = Z (W A) :=
    weight_map_rescale b f t z A
  have ev (i Q : PTm n) :
      g (ofTable b (tableTaylor c.q c.F c.R c.S N i u Q)) = E i Q :=
    of_jet_congr b (weights_table_taylor f c.q c.F c.R c.S N t i u Q c.hq c.hF c.hR hf hm)
  have sx : g (ofTable b (jetRescale c.q c.F c.R c.S N z u)) = Z x := scale u
  have sy : g (ofTable b (jetRescale c.q c.F c.R c.S N z v)) = Z y := scale v
  rw [← const a, ← const (coeffScalar c.q c.F c.R c.S k), ← const e, ← const w,
    ← sx, ← sy, ← ev _ P, ← ev _ dP, ← ev _ ddP, ← ev _ (polyDerivative c.q c.F m ddP)]
  exact key

#print axioms weighted_theta_coordinates

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
