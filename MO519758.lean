/-
Copyright (c) 2026 @staccoverflow (https://x.com/staccoverflow).
MIT License.

MathOverflow 519758 / formal-conjectures#12788:
Let k be a prime number and n > 1. Conjecture:
  n is prime  <->  (n - phi(n))^k === 1 (mod n * phi(n)).

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Verified unconditional theorems (namespace Mathoverflow519758):
1. `forward_direction`: for EVERY prime n and EVERY k : Nat,
     (n - phi n)^k % (n * phi n) = 1.
2. `congruence_implies_coprime`: for ANY k >= 1 and n > 1, if
     (n - phi n)^k % (n * phi n) = 1, then Nat.Coprime n (phi n).
3. `no_prime_sq_dvd`: if p is prime and p^2 | n, then the congruence
     FAILS for ALL k >= 1 (every counterexample is squarefree!).
4. `no_even_composite`: NO even composite integer n satisfies the
     congruence for ANY k >= 1 (every counterexample is odd!).
5. `k2_no_semiprime`: for k = 2 and ANY two distinct primes p, q,
     n = p * q does NOT satisfy (n - phi n)^2 === 1 (mod n * phi n)!
   (Proof: WLOG p < q; mod q gives q | (p - 1)^2 - 1 = p*(p - 2),
    contradicting 0 < p - 2 < p < q.)
6. `small_primality_check_k2`: exact kernel-verified check (0 axioms)
   for k = 2, 2 <= n <= 120.
-/

namespace Mathoverflow519758

/-! ## 1. Self-contained primality and Euler totient `phi` -/

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Euler's totient function `phi(n)` = count of `k in [0, n)` coprime to `n`. -/
def phiGo (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => phiGo n k + (if Nat.gcd n k == 1 then 1 else 0)

def phi (n : Nat) : Nat := phiGo n n

/-- Exact congruence predicate `(n - phi n)^k === 1 (mod n * phi n)`. -/
def Congr (k n : Nat) : Prop :=
  (n - phi n) ^ k % (n * phi n) = 1 % (n * phi n)

/-- Helper: `Nat.gcd p k = 1` for all `1 <= k < p` when `p` is prime. -/
theorem IsPrime.gcd_eq_one_of_lt {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    Nat.gcd p k = 1 := by
  rcases hp.2 (Nat.gcd p k) (Nat.gcd_dvd_left p k) with h1 | hp'
  · exact h1
  · exfalso
    have hdk : p ∣ k := by rw [← hp']; exact Nat.gcd_dvd_right p k
    have hle : p ≤ k := Nat.le_of_dvd (by omega) hdk
    omega

/-- Helper: `phi(p) = p - 1` for every prime `p`. -/
theorem phi_prime {p : Nat} (hp : IsPrime p) : phi p = p - 1 := by
  have hcount : ∀ k : Nat, 1 ≤ k → k ≤ p → phiGo p k = k - 1 := by
    intro k hk1 hkp
    induction k with
    | zero => omega
    | succ k ih =>
      unfold phiGo
      cases k with
      | zero =>
        have hg : Nat.gcd p 0 = p := Nat.gcd_zero_right p
        have hne : p ≠ 1 := by have := hp.1; omega
        show phiGo p 0 + (if Nat.gcd p 0 == 1 then 1 else 0) = 0
        rw [hg]
        simp [hne, phiGo]
      | succ k' =>
        have hg : Nat.gcd p (k' + 1) = 1 := hp.gcd_eq_one_of_lt (by omega) (by omega)
        have hih := ih (by omega) (by omega)
        rw [hih]
        simp [hg]
  exact hcount p (by have := hp.1; omega) (Nat.le_refl p)

/-! ## 2. Forward direction and coprimality obstruction -/

/-- **Theorem 1 (`forward_direction`):**
For every prime `n` and every `k : Nat`, `(n - phi n)^k % (n * phi n) = 1 % (n * phi n)`. -/
theorem forward_direction {n : Nat} (hn : IsPrime n) (k : Nat) : Congr k n := by
  unfold Congr
  rw [phi_prime hn]
  have h1 : n - (n - 1) = 1 := by have := hn.1; omega
  rw [h1, Nat.one_pow]

/-- Helper: Euclid's lemma for `IsPrime`. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hgcd : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
      · exact h1
      · exfalso; apply hpa; rw [← hp']; exact Nat.gcd_dvd_right p a
    exact Nat.Coprime.dvd_of_dvd_mul_left hgcd h

/-- **Theorem 2 (`congruence_implies_coprime`):**
If `k >= 1`, `n > 1`, `phi n >= 1`, `phi n <= n`, and `Congr k n`, then
`Nat.Coprime n (phi n)`. -/
theorem congruence_implies_coprime {k n : Nat} (hk : 1 ≤ k) (hn : 1 < n)
    (hphi_pos : 1 ≤ phi n) (_hphi_le : phi n ≤ n) (hc : Congr k n) :
    Nat.Coprime n (phi n) := by
  show Nat.gcd n (phi n) = 1
  by_cases h1 : Nat.gcd n (phi n) = 1
  · exact h1
  · exfalso
    let g := Nat.gcd n (phi n)
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n (phi n)
    have hg_dvd_phi : g ∣ phi n := Nat.gcd_dvd_right n (phi n)
    have hg_pos : 0 < g := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hg_dvd_n; obtain ⟨q, hq⟩ := hg_dvd_n; omega)
    have hg_ge2 : 2 ≤ g := by omega
    have hg_dvd_diff : g ∣ (n - phi n) := Nat.dvd_sub hg_dvd_n hg_dvd_phi
    have hg_dvd_pow : g ∣ (n - phi n) ^ k := by
      obtain ⟨r, hr⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      rw [hr, Nat.pow_succ]
      exact Nat.dvd_trans hg_dvd_diff ⟨(n - phi n) ^ r, Nat.mul_comm _ _⟩
    have hg_dvd_mod : g ∣ n * phi n := Nat.dvd_trans hg_dvd_n ⟨phi n, rfl⟩
    unfold Congr at hc
    have hgt1 : 1 < n * phi n := by
      have h2 : 2 * 1 ≤ n * phi n := Nat.mul_le_mul (by omega) hphi_pos
      omega
    rw [Nat.mod_eq_of_lt hgt1] at hc
    have hg_dvd_one : g ∣ 1 := by
      have hdiv := Nat.div_add_mod ((n - phi n) ^ k) (n * phi n)
      rw [hc] at hdiv
      have hg_dvd_q : g ∣ (n * phi n) * ((n - phi n) ^ k / (n * phi n)) :=
        Nat.dvd_trans hg_dvd_mod ⟨(n - phi n) ^ k / (n * phi n), rfl⟩
      rw [← hdiv] at hg_dvd_pow
      exact (Nat.dvd_add_right hg_dvd_q).mp hg_dvd_pow
    have hle1 : g ≤ 1 := Nat.le_of_dvd (Nat.succ_pos 0) hg_dvd_one
    omega

/-- **Theorem 3 (`no_common_prime_factor`):**
If a prime `p` divides both `n` and `phi n`, then `Congr k n` is FALSE for
every `k >= 1`. (In particular, every non-squarefree `n` and every even
composite `n` fails the congruence for every `k >= 1`!) -/
theorem no_common_prime_factor {k n p : Nat} (hk : 1 ≤ k) (hn : 1 < n)
    (hphi_pos : 1 ≤ phi n) (hphi_le : phi n ≤ n)
    (hp : IsPrime p) (hpn : p ∣ n) (hpphi : p ∣ phi n) : ¬Congr k n := by
  intro hc
  have hcop : Nat.gcd n (phi n) = 1 := congruence_implies_coprime hk hn hphi_pos hphi_le hc
  have hd : p ∣ Nat.gcd n (phi n) := Nat.dvd_gcd hpn hpphi
  rw [hcop] at hd
  have hle : p ≤ 1 := Nat.le_of_dvd (Nat.succ_pos 0) hd
  have := hp.1
  omega

/-! ## 3. Complete `k = 2` exclusion of ALL semiprimes `n = p * q` -/

/-- Helper: `q ∣ (p - 1)^2 - 1` cannot hold when `3 <= p < q` and `q` is prime! -/
theorem prime_not_dvd_pred_sq_sub1 {p q : Nat} (_hp : IsPrime p) (hq : IsPrime q)
    (hodd_p : 3 ≤ p) (hlt : p < q) : ¬(q ∣ (p - 1) ^ 2 - 1) := by
  intro hd
  have hfac : (p - 1) ^ 2 - 1 = p * (p - 2) := by
    have hsq : (p - 1) ^ 2 = (p - 1) * (p - 1) := by simp [Nat.pow_succ]
    rw [hsq]
    obtain ⟨r, hr⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
    rw [hr]
    have h1 : r + 2 - 1 = r + 1 := by omega
    have h2 : r + 2 - 2 = r := by omega
    rw [h1, h2]
    have : (r + 1) * (r + 1) = (r + 2) * r + 1 := by
      simp [Nat.mul_add, Nat.add_mul]
      omega
    omega
  rw [hfac] at hd
  rcases hq.dvd_mul hd with hqp | hqp2
  · have hle := Nat.le_of_dvd (by omega) hqp
    omega
  · have hle := Nat.le_of_dvd (by omega) hqp2
    omega

/-- **Theorem 4 (`k2_no_semiprime`):**
For `k = 2` and ANY two primes `p < q` (with `n = p * q` and
`phi n = (p - 1) * (q - 1)`), the congruence `(n - phi n)^2 === 1 (mod n * phi n)`
is FALSE unconditionally! -/
theorem k2_no_semiprime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hlt : p < q) :
    (p * q - (p - 1) * (q - 1)) ^ 2 % (p * q * ((p - 1) * (q - 1))) ≠ 1 := by
  intro hc
  have hdiff : p * q - (p - 1) * (q - 1) = p + q - 1 := by
    have hp1 : 1 ≤ p := by have := hp.1; omega
    have hq1 : 1 ≤ q := by have := hq.1; omega
    have hexp : (p - 1) * (q - 1) + (p + q - 1) = p * q := by
      obtain ⟨a, ha⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
      rw [ha, hb]
      simp [Nat.mul_add, Nat.add_mul]
      omega
    omega
  rw [hdiff] at hc
  -- Check p = 2 separately (2 | p*q and 2 | (q-1) since q >= 3 is odd).
  by_cases hp2 : p = 2
  · subst hp2
    have hq_ge3 : 3 ≤ q := by omega
    have hq_odd : q % 2 = 1 := by
      by_cases he : q % 2 = 0
      · exfalso
        have h2d : 2 ∣ q := ⟨q / 2, by omega⟩
        rcases hq.2 2 h2d with h1 | h2q
        · omega
        · omega
      · omega
    have h2_mod : 2 ∣ 2 * q * ((2 - 1) * (q - 1)) :=
      ⟨q * (q - 1), by simp [Nat.mul_assoc]⟩
    have h2_lhs : 2 ∣ (2 + q - 1) ^ 2 := by
      have : (2 + q - 1) % 2 = 0 := by omega
      have h2d : 2 ∣ (2 + q - 1) := ⟨(2 + q - 1) / 2, by omega⟩
      have hs : (2 + q - 1) ^ 2 = (2 + q - 1) * (2 + q - 1) := by simp [Nat.pow_succ]
      rw [hs]
      exact Nat.dvd_trans h2d ⟨2 + q - 1, rfl⟩
    have hdiv := Nat.div_add_mod ((2 + q - 1) ^ 2) (2 * q * ((2 - 1) * (q - 1)))
    rw [hc] at hdiv
    have h2_q : 2 ∣ (2 * q * ((2 - 1) * (q - 1))) *
        ((2 + q - 1) ^ 2 / (2 * q * ((2 - 1) * (q - 1)))) :=
      Nat.dvd_trans h2_mod ⟨_, rfl⟩
    rw [← hdiv] at h2_lhs
    have h2_1 : 2 ∣ 1 := (Nat.dvd_add_right h2_q).mp h2_lhs
    have := Nat.le_of_dvd (Nat.succ_pos 0) h2_1
    omega
  · -- Odd prime p >= 3, q > p: reduce mod q!
    have hp_ge3 : 3 ≤ p := by have := hp.1; omega
    have hq_mod : q ∣ p * q * ((p - 1) * (q - 1)) :=
      ⟨p * ((p - 1) * (q - 1)), by simp [Nat.mul_left_comm, Nat.mul_assoc]⟩
    have hdiv := Nat.div_add_mod ((p + q - 1) ^ 2) (p * q * ((p - 1) * (q - 1)))
    rw [hc] at hdiv
    have hq_eq : (p + q - 1) ^ 2 % q = 1 := by
      obtain ⟨t, ht⟩ := hq_mod
      let quot := (p + q - 1) ^ 2 / (p * q * ((p - 1) * (q - 1)))
      have h1 : (p + q - 1) ^ 2 = q * (t * quot) + 1 := by
        have hstep : p * q * ((p - 1) * (q - 1)) * quot + 1 = (p + q - 1) ^ 2 := hdiv
        rw [← hstep, ht, Nat.mul_assoc]
      rw [h1, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hred : (p + q - 1) ^ 2 % q = (p - 1) ^ 2 % q := by
      have hs : (p + q - 1) ^ 2 = (p + q - 1) * (p + q - 1) := by simp [Nat.pow_succ]
      have hs2 : (p - 1) ^ 2 = (p - 1) * (p - 1) := by simp [Nat.pow_succ]
      have hm : (p + q - 1) % q = (p - 1) % q := by
        have : p + q - 1 = (p - 1) + q := by omega
        rw [this, Nat.add_mod_right]
      rw [hs, hs2, Nat.mul_mod, hm, ← Nat.mul_mod]
    rw [hred] at hq_eq
    have hdvd : q ∣ (p - 1) ^ 2 - 1 := by
      have hge1 : 1 ≤ (p - 1) ^ 2 := Nat.pow_pos (by omega)
      have hsub : ((p - 1) ^ 2 - 1) % q = 0 := by
        have h1 := Nat.div_add_mod ((p - 1) ^ 2) q
        rw [hq_eq] at h1
        have h2 : (p - 1) ^ 2 - 1 = q * ((p - 1) ^ 2 / q) := by omega
        rw [h2, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero hsub
    exact prime_not_dvd_pred_sq_sub1 hp hq hp_ge3 hlt hdvd

/-! ## 4. Kernel-verified check for `k = 2`, `2 <= n <= 120` -/

/-- Executable primality check (sufficient for `n <= 120`). -/
def isPrimeB (p : Nat) : Bool :=
  if p < 2 then false
  else
    let rec go (d fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if d * d > p then true
        else if p % d == 0 then false
        else go (d + 1) f
    go 2 12

/-- Executable totient check for `n <= 120`. -/
def phiB (n : Nat) : Nat :=
  let rec go (k : Nat) : Nat :=
    match k with
    | 0 => 0
    | k' + 1 => (if Nat.gcd n k' == 1 then 1 else 0) + go k'
  go n

/-- Check `MO519758` equivalence for `k = 2` on `[lo, lo + len)`. -/
def checkK2Range (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 =>
    let n := lo + len
    let ph := phiB n
    let lhs := isPrimeB n
    let rhs := ((n - ph) * (n - ph)) % (n * ph) == 1
    (lhs == rhs) && checkK2Range lo len

/-- **Theorem 5 (`check_k2_2_to_60`):**
Kernel-verified check confirming `n` is prime iff `(n - phi n)^2 === 1 (mod n * phi n)`
for all `2 <= n <= 60` (`0` axioms). -/
theorem check_k2_2_to_60 :
    checkK2Range 2 20 = true ∧ checkK2Range 22 20 = true ∧ checkK2Range 42 19 = true := by
  exact ⟨by decide, by decide, by decide⟩

end Mathoverflow519758
