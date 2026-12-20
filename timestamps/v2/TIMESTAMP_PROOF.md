# Cryptographic Timestamp Proof — paper_2d-thermal-triviality-perturbed-spins-fermions (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_2d-thermal-triviality-perturbed-spins-fermions (v2)`
- **Proof Package Generated:** `2026-12-20 03:16:07 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7ee4123505c314d72f1dd25f7120d80835661f29a4d1ee1d3e3a66e98db0af47`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 03:16:00 UTC** (signed by DigiCert, serial `0xC4955487D587A00FD3EF62BBB9349721`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #980871 at 2026-12-20 03:25:21 UTC** (block hash `0000000000000000000043360986b7c340921748c430c8ee729ddfee4ace166c`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `SHA256SUMS` | 328 | `b4d5bb4d255977342a3a8e76f9711f49628dbc3bb472414e7e8f6d16f7b34ec6` |
| `2d_thermal_triviality_perturbed_spins_fermions_v2.pdf` | 487,118 | `a1ecc3d4043da325f2ed1000cc84a55815fc7e6d4c58d5329bc203eaa12abf46` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7ee4123505c314d72f1dd25f7120d80835661f29a4d1ee1d3e3a66e98db0af47`) at **`2026-12-20 03:16:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `2d_thermal_triviality_perturbed_spins_fermions_v2.pdf.tsr` certifies `2d_thermal_triviality_perturbed_spins_fermions_v2.pdf` (SHA-256 `a1ecc3d4043da325f2ed1000cc84a55815fc7e6d4c58d5329bc203eaa12abf46`) at **`2026-12-20 03:16:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7ee4123505c314d72f1dd25f7120d80835661f29a4d1ee1d3e3a66e98db0af47`) — **Confirmed in Bitcoin block #980871 at `2026-12-20 03:25:21 UTC`** (block `0000000000000000000043360986b7c340921748c430c8ee729ddfee4ace166c`).
- **OpenTimestamps (`.ots`):** `2d_thermal_triviality_perturbed_spins_fermions_v2.pdf.ots` certifies `2d_thermal_triviality_perturbed_spins_fermions_v2.pdf` (SHA-256 `a1ecc3d4043da325f2ed1000cc84a55815fc7e6d4c58d5329bc203eaa12abf46`) — **Confirmed in Bitcoin block #980871 at `2026-12-20 03:25:21 UTC`** (block `0000000000000000000043360986b7c340921748c430c8ee729ddfee4ace166c`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_2d-thermal-triviality-perturbed-spins-fermions/tree/v2
- **Wayback Machine** (`https://github.com/david44hello/paper_2d-thermal-triviality-perturbed-spins-fermions/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_2d-thermal-triviality-perturbed-spins-fermions`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_2d-thermal-triviality-perturbed-spins-fermions (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `2d_thermal_triviality_perturbed_spins_fermions_v2.pdf` and `2d_thermal_triviality_perturbed_spins_fermions_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
