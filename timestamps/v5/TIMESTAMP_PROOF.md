# Cryptographic Timestamp Proof — paper_higman-mclaughlin-1961-xia-equations (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_higman-mclaughlin-1961-xia-equations (v5)`
- **Proof Package Generated:** `2026-12-23 04:37:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b62fec37824e2cdc6c86791ea69d0c3aa8c80ed6a3048246069bd2a086111ccb`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:37:11 UTC** (signed by DigiCert, serial `0x0DDFA35E226BC5651A578AE97982B8BF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:37 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v5_frozen.pdf` | 557,872 | `f676b958e0c295c414b285daa78ce1b59a98ce69944cab5110699b8dd59ee03d` |
| `Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v5.tex` | 116,934 | `c5458c41fc4abcf16320e80c2f88060c378fb445f50bcf711941359a68e972e8` |
| `Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v5_source.zip` | 37,575 | `c540e9d7f9bcdace7fb0466ddb516cbe3f6d9b10b9d5e24707acebdc7a12a242` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b62fec37824e2cdc6c86791ea69d0c3aa8c80ed6a3048246069bd2a086111ccb`) at **`2026-12-23 04:37:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v5_frozen.pdf.tsr` certifies `Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v5_frozen.pdf` (SHA-256 `f676b958e0c295c414b285daa78ce1b59a98ce69944cab5110699b8dd59ee03d`) at **`2026-12-23 04:37:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b62fec37824e2cdc6c86791ea69d0c3aa8c80ed6a3048246069bd2a086111ccb`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:37 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v5_frozen.pdf.ots` certifies `Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v5_frozen.pdf` (SHA-256 `f676b958e0c295c414b285daa78ce1b59a98ce69944cab5110699b8dd59ee03d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:37 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551817
- **GitHub:** https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551817`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_higman-mclaughlin-1961-xia-equations (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v5_frozen.pdf` and `Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v5_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
