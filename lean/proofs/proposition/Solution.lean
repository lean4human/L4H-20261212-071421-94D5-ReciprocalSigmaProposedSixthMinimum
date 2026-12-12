import Target

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

private def SigmaSixth.total (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, 1 / (sigma 1 d : ℚ)

private theorem SigmaSixth.total_mul {m n : ℕ} (h : m.Coprime n) :
    SigmaSixth.total (m * n) = SigmaSixth.total m * SigmaSixth.total n := by
  let reciprocal : ArithmeticFunction ℚ := (ζ : ArithmeticFunction ℚ).pdiv (sigma 1)
  have htotal (n : ℕ) : SigmaSixth.total n = (reciprocal * ζ) n := by
    rw [coe_mul_zeta_apply]
    apply sum_congr rfl
    intro d hd
    have hd0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [reciprocal, pdiv_apply, zeta_apply_ne hd0]
  have hrec : reciprocal.IsMultiplicative :=
    isMultiplicative_zeta.natCast.pdiv isMultiplicative_sigma.natCast
  simpa only [htotal] using (hrec.mul isMultiplicative_zeta.natCast).map_mul_of_coprime h

private theorem SigmaSixth.total_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    SigmaSixth.total (p ^ a) =
      ∑ i ∈ range (a + 1), 1 / ((∑ j ∈ range (i + 1), p ^ j : ℕ) : ℚ) := by
  unfold SigmaSixth.total
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [sigma_one_apply_prime_pow hp]

private theorem SigmaSixth.witness_total :
    SigmaSixth.total 204614292026733833316841991529248485168966921782532186656980932752000 =
      33838113030171134856776155691642374951937 / 5639406579181437666993172697610977280000 := by
  change SigmaSixth.total
    (2 ^ 7 * (3 ^ 5 * (5 ^ 3 * (7 ^ 3 * (11 ^ 2 * (13 ^ 2 * (17 ^ 1 * (19 ^ 1 * (23 ^ 1 * (29 ^
      1 * (31 ^ 1 * (37 ^ 1 * (41 ^ 1 * (43 ^ 1 * (47 ^ 1 * (53 ^ 1 * (59 ^ 1 * (61 ^ 1 * (67 ^
      1 * (71 ^ 1 * (73 ^ 1 * (79 ^ 1 * (83 ^ 1 * (89 ^ 1 * (97 ^ 1 * (101 ^ 1 * (103 ^ 1 * (107
      ^ 1 * (109 ^ 1 * (113 ^ 1 * (127 ^ 1 * (131 ^ 1 * (137 ^ 1 * (139 ^ 1 * (149 ^ 1 * (151 ^
      1)))))))))))))))))))))))))))))))))))) = _
  repeat rw [SigmaSixth.total_mul (by decide)]
  rw [SigmaSixth.total_pow (by decide : Nat.Prime 2),
    SigmaSixth.total_pow (by decide : Nat.Prime 3),
    SigmaSixth.total_pow (by decide : Nat.Prime 5),
    SigmaSixth.total_pow (by decide : Nat.Prime 7),
    SigmaSixth.total_pow (by decide : Nat.Prime 11),
    SigmaSixth.total_pow (by decide : Nat.Prime 13),
    SigmaSixth.total_pow (by decide : Nat.Prime 17),
    SigmaSixth.total_pow (by decide : Nat.Prime 19),
    SigmaSixth.total_pow (by decide : Nat.Prime 23),
    SigmaSixth.total_pow (by decide : Nat.Prime 29),
    SigmaSixth.total_pow (by decide : Nat.Prime 31),
    SigmaSixth.total_pow (by decide : Nat.Prime 37),
    SigmaSixth.total_pow (by decide : Nat.Prime 41),
    SigmaSixth.total_pow (by decide : Nat.Prime 43),
    SigmaSixth.total_pow (by decide : Nat.Prime 47),
    SigmaSixth.total_pow (by decide : Nat.Prime 53),
    SigmaSixth.total_pow (by decide : Nat.Prime 59),
    SigmaSixth.total_pow (by decide : Nat.Prime 61),
    SigmaSixth.total_pow (by decide : Nat.Prime 67),
    SigmaSixth.total_pow (by decide : Nat.Prime 71),
    SigmaSixth.total_pow (by decide : Nat.Prime 73),
    SigmaSixth.total_pow (by decide : Nat.Prime 79),
    SigmaSixth.total_pow (by decide : Nat.Prime 83),
    SigmaSixth.total_pow (by decide : Nat.Prime 89),
    SigmaSixth.total_pow (by decide : Nat.Prime 97),
    SigmaSixth.total_pow (by decide : Nat.Prime 101),
    SigmaSixth.total_pow (by decide : Nat.Prime 103),
    SigmaSixth.total_pow (by decide : Nat.Prime 107),
    SigmaSixth.total_pow (by decide : Nat.Prime 109),
    SigmaSixth.total_pow (by decide : Nat.Prime 113),
    SigmaSixth.total_pow (by decide : Nat.Prime 127),
    SigmaSixth.total_pow (by decide : Nat.Prime 131),
    SigmaSixth.total_pow (by decide : Nat.Prime 137),
    SigmaSixth.total_pow (by decide : Nat.Prime 139),
    SigmaSixth.total_pow (by decide : Nat.Prime 149),
    SigmaSixth.total_pow (by decide : Nat.Prime 151)]
  norm_num [Finset.sum_range_succ]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  change IsLeast {k : ℕ | 0 < k ∧ ⌊SigmaSixth.total k⌋ = (6 : ℤ)}
    5354073974699535305124032111682002028587967786642925550857667740344000 at h
  have hw : 204614292026733833316841991529248485168966921782532186656980932752000 ∈
      {k : ℕ | 0 < k ∧ ⌊SigmaSixth.total k⌋ = (6 : ℤ)} := by
    refine ⟨by decide, Int.floor_eq_iff.mpr ?_⟩
    rw [SigmaSixth.witness_total]
    norm_num
  have hle := h.2 hw
  exact (by decide : ¬ (5354073974699535305124032111682002028587967786642925550857667740344000 : ℕ) ≤
    204614292026733833316841991529248485168966921782532186656980932752000) hle
