// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
/* SPDX-License-Identifier: MIT
 *
 * umst_ffi.h — C header for the material-agnostic UMST thermodynamic gate FFI
 *
 * Cement chemistry (hydration, Powers, from_mix) moved to umst_concrete_ffi.h.
 *
 * ABI **10** (2026-12-07): `umst_ffi_pq_table`, the PQ slot of the Rust-against-Haskell differential.
 * ABI **9** (2026-06-10): pure `umst_gate_check` (no filter handle); cement symbols removed.
 * ABI **8** (2026-04-21): `umst_ffi_abi_version_expected` + min-compatible gate.
 */

#ifndef UMST_FFI_H
#define UMST_FFI_H

#include <stddef.h>
#include <stdint.h>

#define UMST_FFI_ABI_VERSION 10u
#define UMST_FFI_ABI_VERSION_MIN_COMPATIBLE 10u

#ifdef __cplusplus
extern "C" {
#endif

/* Gate check — returns 1 if admissible, 0 if rejected (pure; no filter handle). */
int32_t umst_gate_check(
    double old_density,
    double old_free_energy,
    double old_hydration,
    double old_strength,
    double new_density,
    double new_free_energy,
    double new_hydration,
    double new_strength,
    double new_max_strength,
    double dt
);

double umst_dissipation(
    double old_density,
    double new_density,
    double old_free_energy,
    double new_free_energy,
    double dt
);

double umst_credit_greedy_sum(
    size_t n,
    const double* weights,
    const unsigned char* admissible
);

double umst_dignity_step(
    double temperature_k,
    double current_dignity,
    double delta_mi_bits,
    double delta_energy_j
);

double umst_eta_cog(
    double temperature_k,
    double dignity_value,
    double delta_mi_bits,
    double delta_energy_j
);

double umst_rho_mi_bits(double rho);

uint64_t umst_n_warmup(double epsilon, double delta, double rho_min);

uint64_t umst_n_quantile(double epsilon, double delta, double rho_min, double q);

uint32_t umst_ffi_abi_version(void);

uint32_t umst_ffi_abi_version_expected(void);

/* The Present PQ functions, one exported symbol name per line; static, never freed (ABI 10). */
const char *umst_ffi_pq_table(void);

/* FIPS 203 ByteEncode12 / ByteDecode12 (Algorithms 5 and 6, d = 12), FORMAL-PQ-MLKEM-CHECKED-KEY-AND-IMPLICIT-REJECTION.
 * Return codes: 0 ok, -1 a null pointer (nothing written), 1 a coefficient not below q (its index in *refused_index,
 * out untouched), 2 a reduction input out of range (never returned by the codec). */
#define UMST_PQ_OK 0
#define UMST_PQ_NULL_POINTER (-1)
#define UMST_PQ_COEFFICIENT_NOT_REDUCED 1
#define UMST_PQ_INPUT_OUT_OF_RANGE 2

/* coeffs: 256 values in [0, q); out: 384 bytes. */
int32_t umst_pq_byte_encode12(const uint16_t *coeffs, uint8_t *out, uint32_t *refused_index);

/* bytes: 384 bytes; out: 256 values, each 12-bit segment reduced modulo q (total). */
int32_t umst_pq_byte_decode12(const uint8_t *bytes, uint16_t *out);

/* The hybrid KEM combiner input K1 || K2 || c1 || c2 || ek1 || ek2 || dom (FORMAL-PQ-HYBRID-COMBINER-AND-DOWNGRADE-REFUSAL).
 * Return codes beyond the ones above: 3 downgrade (the profile does not admit the suite), 4 domain unknown (the tag names
 * no suite, or the suite has no combiner layout), 5 a component of the wrong length, 6 the profile's list is absent,
 * 7 ek1 fails the FIPS 203 section 7.2 check, 8 an unknown profile byte, 9 out_cap too small (the needed length in
 * *out_len, out untouched), 10 the hash module refused (never returned by the input). -1 when ptrs, lens or out_len is null,
 * out is null with out_cap > 0, or a component pointer is null with a non-zero length. */
#define UMST_PQ_HYBRID_DOWNGRADE 3
#define UMST_PQ_HYBRID_DOMAIN_UNKNOWN 4
#define UMST_PQ_HYBRID_COMPONENT_UNCHECKED 5
#define UMST_PQ_HYBRID_PROFILE_UNJUDGED 6
#define UMST_PQ_HYBRID_KEY_REFUSED 7
#define UMST_PQ_PROFILE_UNKNOWN 8
#define UMST_PQ_OUTPUT_TOO_SMALL 9
#define UMST_PQ_HYBRID_HASH_REFUSED 10
#define UMST_PQ_PROFILE_NIST_LEVEL3 1u
#define UMST_PQ_PROFILE_CNSA2 2u

/* ptrs and lens: the 6 components K1, K2, c1, c2, ek1 (unchecked), ek2; a null pointer with length 0 is empty. */
#define UMST_PQ_COMBINER_COMPONENTS 6u

int32_t umst_pq_combiner_input(uint8_t profile, uint16_t suite_tag, const uint8_t *const *ptrs, const size_t *lens,
                               uint8_t *out, size_t out_cap, size_t *out_len);

#ifdef __cplusplus
}
#endif

#endif /* UMST_FFI_H */
